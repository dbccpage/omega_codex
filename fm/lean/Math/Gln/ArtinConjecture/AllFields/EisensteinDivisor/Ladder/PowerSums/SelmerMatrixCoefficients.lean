import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.PowerSums.Residues
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.SelmerMatrix
noncomputable section
namespace ArtinAllFields.EisensteinLadder.PowerSumMasses.PowerSumResidues
open ArtinSoluble IsLocalRing PowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S : F.Lev} {A B ι α : Type} [CommRing A] [CommRing B]

theorem ev_coeff [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] {l : Filter α} {x : α → Matrix ι ι A} {y} (h : Tends A l x y) (ψ : A →+* B⟦X⟧)
    (nil : ∀ a ∈ maximalIdeal A, IsNilpotent (constantCoeff (ψ a))) (d : ℕ) : ∀ᶠ a in l, ∀ i k, coeff d (ψ (y i k)) = coeff d (ψ (x a i k)) := by
  obtain ⟨N, -, h⟩ := h
  obtain ⟨m, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := Ring.jacobson A) (J := (Ideal.span {X ^ (d + 1)}).comap ψ) (fun a ha => by
    obtain ⟨k, e⟩ := nil a (Ring.jacobson_le_of_isMaximal _ ha)
    refine ⟨k * (d + 1), Ideal.mem_span_singleton.2 ?_⟩
    rw [map_pow, pow_mul]
    exact pow_dvd_pow_of_dvd (X_dvd_iff.2 (by rwa [map_pow])) _) (IsNoetherian.noetherian _)
  refine (h m).mono fun a h i k => ?_
  have : (x a - y) i k ∈ Ring.jacobson A ^ m := Submodule.smul_induction_on (p := fun z : Matrix ι ι A => z i k ∈ _) h
    (fun _ h _ _ => Ideal.mul_mem_right _ _ h) fun _ _ => add_mem
  have := X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (le this)) d d.lt_succ_self
  rwa [Matrix.sub_apply, map_sub, map_sub, sub_eq_zero, eq_comm] at this

@[elab_as_elim] theorem ind {G : Type} [Group G] {P : MonoidAlgebra ℤ G → Prop} (x) (a : ∀ g, P (.of ℤ G g)) (b : ∀ x y, P x → P y → P (x + y))
    (c : ∀ (n : ℤ) x, P x → P (n • x)) : P x := MonoidAlgebra.induction_on x a b c

def one : Multiplicative ℤ_[p] ≃ₜ* Multiplicative (Unit → ℤ_[p]) :=
  .mk' (Homeomorph.funUnique Unit ℤ_[p]).symm fun _ _ => rfl

def iwasawaEquivPowerSeries [PComplete p A] : Iwasawa A (Multiplicative ℤ_[p]) ≃ₐ[A] A⟦X⟧ := Iwasawa.coords A one

theorem map_iwasawaEquivPowerSeries [PComplete p A] [PComplete p B] (f : A →+* B) (x) : map f (iwasawaEquivPowerSeries (p := p) x) = iwasawaEquivPowerSeries (Iwasawa.mapCoeff _ f x) :=
  (Iwasawa.coords_mapCoeff _ f x).symm

theorem of_tends {G A' σ : Type} [Group G] [CommRing A'] [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing A'] [IsNoetherianRing A'] [CA.IsCNL B]
    [PComplete p B] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {τ : MatRep G ι A} {χ : MatRep G Unit A'} (ρ : MatRep G ι B)
    {l : Ultrafilter α} (D : α → Matrix σ σ (MonoidAlgebra ℤ G)) (tτ : ∀ x, Tends A l (fun a => τ.alg (x a)) (τ.lim A l x))
    (tχ : ∀ x, Tends A' l (fun a => χ.alg (x a)) (χ.lim A' l x)) (ψ : A →+* B⟦X⟧) (θ : A' →+* ℤ_[p]⟦X⟧) (lψ : ∀ a, IsUnit (ψ a) → IsUnit a)
    (lθ : ∀ a, IsUnit (θ a) → IsUnit a) (e : ∀ g i k, ψ (τ g i k) = map (padicIntHom p B) (θ (χ g () ())) * PowerSeries.C (ρ g i k))
    (triv : ∀ g i k, (ρ g - 1) i k ∈ maximalIdeal B) (ne : map PadicInt.toZMod (θ (χ.limMat A' l D).det) ≠ 0) :
    ∃ W : Polynomial B, W.Monic ∧ W.map (residue B) = (.X - 1) ^ W.natDegree ∧ Associated (ψ (τ.limMat A l D).det) (sh W) ∧
      ∀ j k : ℕ, ∃ t ∈ AddSubgroup.closure (Set.range fun g => (ρ g).trace), psum j W - t ∈ maximalIdeal B ^ k := by
  have pm := PComplete.mem_maximalIdeal p B
  have : CharP (ResidueField B) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa only [map_natCast] using (residue_eq_zero_iff _).2 pm)
  generalize padicIntHom p B = z at e
  obtain ⟨c, hc⟩ : ∃ c : ZMod p →+* ResidueField B, ∀ a, residue B (z a) = c (PadicInt.toZMod a) := ⟨_, BaseChange₃.AuxiliaryPrimeTowers.eq_fp ((residue B).comp z)⟩
  have mψ (a) (h : a ∈ maximalIdeal A) : constantCoeff (ψ a) ∈ maximalIdeal B := fun u => h (lψ a (isUnit_iff_constantCoeff.2 u))
  have mθ (a) (h : a ∈ maximalIdeal A') : PadicInt.toZMod (constantCoeff (θ a)) = 0 :=
    PadicInt.ker_toZMod.ge fun u => h (lθ a (isUnit_iff_constantCoeff.2 u))
  obtain ⟨N, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ne X_irreducible
  obtain ⟨v, hv⟩ := map_surjective _ (ZMod.ringHom_surjective (PadicInt.toZMod (p := p))) u.1
  have al {R κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ] (ρ : MatRep G κ R) (g) : ρ.alg (.of ℤ G g) = ρ g := MonoidAlgebra.lift_of _ _
  have rs (x d i k) : residue B (coeff d (ψ (τ.alg x i k))) = residue B (z (coeff d (θ (χ.alg x () ())))) * residue B ((1 : Matrix ι ι B) i k) := by
    refine ind x (fun g => ?_) (fun a b h k => ?_) fun n a h => ?_
    · rw [al, al, e, coeff_mul_C, coeff_map, map_mul]; exact congrArg _ (Ideal.Quotient.eq.2 (triv g i k))
    · simp only [map_add, Matrix.add_apply, h, k, add_mul]
    · simp only [map_zsmul, Matrix.smul_apply, h, smul_mul_assoc]
  obtain ⟨W, m, r, as, H⟩ := exists_poly z (M := ψ.mapMatrix (τ.limMat A l D)) (A := .of fun a b => θ (χ.limMat A' l D (a, ()) (b, ()))) (v := v) (l := N)
    (by
      ext a b d
      obtain ⟨s, h, k⟩ := ((ev_coeff (tτ (D · a.1 b.1)) ((map (residue B)).comp ψ) (fun a h => ⟨1, (pow_one _).trans ((residue_eq_zero_iff _).2 (mψ a h))⟩) d).and
        (ev_coeff (tχ (D · a.1 b.1)) ((map PadicInt.toZMod).comp θ) (fun a h => ⟨1, (pow_one _).trans (mθ a h)⟩) d)).exists
      simp only [RingHom.comp_apply, coeff_map] at h k
      simp only [Matrix.kroneckerMap_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
      split_ifs with o <;> simp [MatRep.limMat, h, rs, hc, k, o])
    (by
      have d : (Matrix.of fun a b => θ (χ.limMat A' l D (a, ()) (b, ()))).det = θ (χ.limMat A' l D).det := by
        rw [RingHom.map_det, ← Matrix.det_reindex_self (Equiv.prodPUnit σ)]; rfl
      have this (x) : map (residue B) (map z x) = map c (map PadicInt.toZMod x) := by ext; simp [hc]
      rw [this, d, mul_comm, map_mul, hv, hu, map_pow, map_X])
  refine ⟨W, m, r, by rwa [RingHom.map_det], fun j k => ?_⟩
  obtain ⟨R, _, f, hf⟩ : ∃ (R : Type) (_ : CommRing R) (f : B →+* R), ∀ a b, a - b ∈ maximalIdeal B ^ k ↔ f a = f b :=
    ⟨_, _, Ideal.Quotient.mk _, fun _ _ => Ideal.Quotient.eq.symm⟩
  let L := (f.mapMatrix.comp ρ.alg).range.comap f.mapMatrix
  have cg {a b} (h : a ∈ L) (e : ∀ i k, f (b i k) = f (a i k)) : (b : Matrix ι ι B) ∈ L := h.imp fun _ h => h.trans (Matrix.ext e).symm
  have hz (a) : z a • 1 ∈ L := by
    obtain ⟨b, h⟩ := Ideal.mem_span_singleton.1 (a.appr_spec k)
    have := (hf (z a) (z (a.appr k))).1 (by rw [← map_sub, h, map_mul, map_pow, map_natCast]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow pm k))
    exact cg (nsmul_mem L.one_mem (a.appr k)) fun i k => by rw [Matrix.smul_apply, Matrix.smul_apply]; simp [this]
  have hx (x d) : Matrix.of (fun i k => coeff d (ψ (τ.alg x i k))) ∈ L := by
    refine ind x (fun g => ?_) (fun a b h k => ?_) fun n a h => ?_
    · exact cg (L.mul_mem (hz (coeff d (θ (χ g () ())))) (y := ρ g) ⟨_, congrArg f.mapMatrix (al ρ g)⟩) fun i k => by rw [al]; simp [e]
    · exact cg (add_mem h k) (by simp)
    · exact cg (zsmul_mem h n) fun _ _ => by simp only [map_zsmul, Matrix.smul_apply, Matrix.of_apply]
  obtain ⟨t, ⟨x, h⟩, ht⟩ := H L hz (fun d a b => by
    obtain ⟨s, h⟩ := (ev_coeff (tτ (D · a b)) ((map f).comp ψ) (fun a h => ⟨k, show f (constantCoeff (ψ a)) ^ k = 0 by
      rw [← map_pow, ← f.map_zero, ← hf, sub_zero]; exact Ideal.pow_mem_pow (mψ a h) k⟩) d).exists
    exact cg (hx (D s a b) d) h) j k
  refine ⟨(ρ.alg x).trace, ?_, ?_⟩
  · refine ind x (fun g => ?_) (fun a b h k => ?_) fun n a h => ?_
    · rw [al]; exact AddSubgroup.subset_closure ⟨g, rfl⟩
    · rw [map_add, Matrix.trace_add]; exact add_mem h k
    · rw [map_zsmul, Matrix.trace_smul]; exact zsmul_mem h n
  · rw [hf] at ht ⊢
    rw [ht, AddMonoidHom.map_trace, AddMonoidHom.map_trace]; exact congrArg Matrix.trace h.symm

theorem main [CA.IsCNL B] {ρ : MatRep F.G (Fin (n + 1)) B} (hρ : ρ.IsRep B S.set)
    (triv : ∀ g i k, (ρ g - 1) i k ∈ maximalIdeal B) {c : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p]} (hc : S.IsAxis c)
    {τ : MatRep F.G (Fin (n + 1)) (Iwasawa B (Multiplicative ℤ_[p]))} (hτ : ∀ g i k, τ g i k = Iwasawa.of B (c (S.toCl g)) * algebraMap B _ (ρ g i k)) :
    ∃ W : Polynomial B, W.Monic ∧ W.map (residue B) = (Polynomial.X - 1) ^ W.natDegree ∧
      τ.selmerDetIdeal (Iwasawa B (Multiplicative ℤ_[p])) S.set (S.set \ E.P) = Ideal.span {Polynomial.aeval (Iwasawa.of B (Multiplicative.ofAdd (1 : ℤ_[p]))) W} ∧
      ∀ j k : ℕ, ∃ t ∈ AddSubgroup.closure (Set.range fun g => (ρ g).trace), psum j W - t ∈ maximalIdeal B ^ k := by
  have : PComplete p B := .of_mem (maximalIdeal B) hρ.p_mem
  have rτ : τ.IsRep (Iwasawa B (Multiplicative ℤ_[p])) S.set := by
    have : IsLocalHom (Iwasawa.push B c).toRingHom := ⟨(Iwasawa.isLocalHom_push (p := p) c).1⟩
    convert (ArtinSoluble.System.isRep_univRep hρ S.isLevel).localHom (Iwasawa.push B c).toRingHom using 1
    refine MonoidHom.ext fun g => Matrix.ext fun i k => ?_
    simp [hτ]
  have : CA.IsCNL ℤ_[p] := {}
  have rχ := ArtinSoluble.C.isRep_universalChar ℤ_[p] S.isLevel
  have b := IsBalanced.xi F.le S.isLevel
  obtain ⟨r, D, u, hD⟩ := b.exists_model ((rτ.cont.virtProP rτ.p_mem).inf (rχ.cont.virtProP rχ.p_mem) rτ.cont.isClosed_ker' rχ.cont.isClosed_ker')
    fun g h => ⟨rτ.unr g h, rχ.unr g h⟩
  obtain ⟨W, m, r, as, H⟩ := of_tends (p := p) ρ D (rτ.cont.tends_lim rτ.p_mem (Net.stages _)) (rχ.cont.tends_lim rχ.p_mem _) iwasawaEquivPowerSeries.toAlgHom.toRingHom
    (iwasawaEquivPowerSeries.toAlgHom.comp (Iwasawa.push ℤ_[p] c)).toRingHom (fun a h => by simpa using h.map (iwasawaEquivPowerSeries (p := p)).symm)
    (fun a h => (Iwasawa.isLocalHom_push (p := p) c).1 a (by simpa using h.map (iwasawaEquivPowerSeries (p := p)).symm)) (fun g i k => by simp [hτ, map_iwasawaEquivPowerSeries]) triv fun h => by
      obtain ⟨a, e : S.zeta = _⟩ := Ideal.span_singleton_le_span_singleton.1 ((rχ.span_selDet b).trans (b.selIdeal_eq_lim hD rχ inf_le_right)).le
      have : map PadicInt.toZMod (iwasawaEquivPowerSeries (Iwasawa.push ℤ_[p] c S.zeta)) = 0 := by rw [e, map_mul, map_mul, map_mul]; exact mul_eq_zero_of_left h _
      rw [map_iwasawaEquivPowerSeries, map_eq_zero_iff _ iwasawaEquivPowerSeries.injective, ← RingHom.mem_ker, Iwasawa.ker_mapCoeff _ (IsNoetherian.noetherian _)] at this
      exact hc.zeta (by simpa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Ideal.mem_span_singleton] using this)
  refine ⟨W, m, r, ?_, H⟩
  rw [sh, ← show iwasawaEquivPowerSeries (Iwasawa.of B (Multiplicative.ofAdd (1 : ℤ_[p]))) = 1 + X from Iwasawa.coords_of_basis one (), Polynomial.aeval_algHom_apply] at as
  rw [b.selIdeal_eq_lim hD rτ inf_le_left, le_antisymm_iff, Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
  have key : ∀ x y : Iwasawa B (Multiplicative ℤ_[p]), iwasawaEquivPowerSeries x ∣ iwasawaEquivPowerSeries y → x ∣ y := fun x y ⟨z, h⟩ =>
    ⟨iwasawaEquivPowerSeries.symm z, iwasawaEquivPowerSeries.injective (by first | (rw [map_mul, AlgEquiv.apply_symm_apply]; exact h) | simpa using h)⟩
  exact ⟨key _ _ as.symm.dvd, key _ _ as.dvd⟩

end ArtinAllFields.EisensteinLadder.PowerSumMasses.PowerSumResidues
