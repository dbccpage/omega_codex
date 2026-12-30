import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.PowerSums.Artinian
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Raising
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Shirshov
import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.EisensteinLadder.PowerSumMasses.PowerSumSubstitution
open ArtinSoluble Gal IsLocalRing
open Function (Injective Surjective)
variable {p r n : ℕ} [Fact p.Prime] {A R : Type} [CommRing A] [CA.IsCNL A] [CommRing R]

theorem exists_local [PComplete p A] (a : Fin r → A) (h : ∀ k, a k ∈ maximalIdeal A) :
    ∃ ψ : MvPowerSeries (Fin r) ℤ_[p] →+* A, IsLocalHom ψ ∧ ∀ k, ψ (.X k) = a k := by
  obtain ⟨f, e⟩ := CA.exists_eval (R := A) _ a h
  have := IsLocalHom.of_surjective f.toRingHom fun a => ⟨_, f.commutes a⟩
  have : IsLocalHom (padicIntHom p A) := ((local_hom_TFAE _).out 4 1 rfl rfl).1 (by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]; exact PComplete.mem_maximalIdeal p A)
  exact ⟨f.toRingHom.comp (MvPowerSeries.map (padicIntHom p A)), RingHom.isLocalHom_comp _ _, by simp [e]⟩

def Def (I : Ideal R) (ψ φ : MvPowerSeries (Fin r) ℤ_[p] →+* R) : Prop := (∀ z, φ (.C z) = ψ (.C z)) ∧ ∀ f, φ f - ψ f ∈ I

theorem Def.map {R' : Type} [CommRing R'] {I : Ideal R} {ψ φ : MvPowerSeries (Fin r) ℤ_[p] →+* R} (h : Def I ψ φ) (g : R →+* R') {J} (le : I ≤ .comap g J) :
    Def J (g.comp ψ) (g.comp φ) := ⟨fun z => congrArg g (h.1 z), fun f => by simpa using le (h.2 f)⟩

theorem existsUnique_def (I : Ideal R) (co : IsAdicComplete I R) (hp : (p : R) ∈ I) (ψ : MvPowerSeries (Fin r) ℤ_[p] →+* R) (c : Fin r → R)
    (h : ∀ k, c k - ψ (.X k) ∈ I) : ∃! φ, Def I ψ φ ∧ ∀ k, φ (.X k) = c k := by
  rw [← I.mk_ker] at co
  refine (existsUnique_congr fun φ => ?_).1 ((PEtale.mvPowerSeries (p := p) (A := ℤ_[p]) (Fin r)).lift (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    ⟨1, (pow_one _).trans (Ideal.Quotient.eq_zero_iff_mem.2 hp)⟩ (MvPolynomial.eval₂Hom (ψ.comp MvPowerSeries.C) c) ((Ideal.Quotient.mk I).comp ψ)
    (MvPolynomial.ringHom_ext (by simp) fun k => by simpa using (Ideal.Quotient.eq.2 (h k)).symm))
  rw [MvPolynomial.ringHom_ext'_iff, Def, and_right_comm]
  simp [RingHom.ext_iff, Ideal.Quotient.eq]

open scoped MvPowerSeries.WithPiTopology in
theorem mem_of_forall [IsLocalRing R] [IsNoetherianRing R] (φ : MvPowerSeries (Fin r) ℤ_[p] →+* R) {b}
    (h : ∀ k : ℕ, ∃ f, φ f - b ∈ maximalIdeal R ^ (k + 1)) : b ∈ φ.range := by
  have : CompactSpace (MvPowerSeries (Fin r) ℤ_[p]) := inferInstanceAs (CompactSpace ((Fin r →₀ ℕ) → ℤ_[p]))
  have cl (k : ℕ) : IsClosed {f | φ f - b ∈ maximalIdeal R ^ (k + 1)} := (h k).elim fun g m => by
    convert (Ideal.isCompact_of_fg (IsNoetherian.noetherian ((maximalIdeal R ^ (k + 1)).comap φ))).isClosed.preimage (continuous_sub_right g) using 1
    ext f
    rw [Set.mem_setOf, ← Submodule.sub_mem_iff_left _ m]; simp
  obtain ⟨f, m⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun k => {f | φ f - b ∈ maximalIdeal R ^ (k + 1)})
    (fun k _ m => Ideal.pow_le_pow_right (k + 1).le_succ m) h (cl 0).isCompact cl
  exact ⟨f, sub_eq_zero.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top).le
    (Ideal.mem_iInf.2 fun k => Ideal.pow_le_pow_right k.le_succ (Set.mem_iInter.1 m k)))⟩

theorem complete_nil {I : Ideal R} : IsNilpotent I → IsAdicComplete I R := fun ⟨k, e⟩ =>
  { haus' := fun x h => by simpa [e] using h k
    prec' := fun f h => ⟨f k, fun j => (le_total j k).elim h fun l => by rw [show f k = f j by simpa [e] using h l]⟩ }

section
variable [Algebra A R]

variable (A) in
def Closed (C : Subring R) : Prop := ∀ N : Submodule A R, N.FG → ∀ b, (∀ k : ℕ, ∃ t ∈ C, b - t ∈ maximalIdeal A ^ k • N) → b ∈ C

theorem closed_of_finite {Z B : Type} [CommRing Z] [CA.IsCNL Z] [CommRing B] [Algebra A B] [Module.Finite A B] (ι : B →ₐ[A] R) (inj : Injective ι)
    (ψ : Z →+* A) [IsLocalHom ψ] (φ : Z →+* B) (nil : ∀ f, IsNilpotent (φ f - algebraMap A B (ψ f))) : Closed A (ι.toRingHom.comp φ).range := by
  intro N fg b h
  let P := LinearMap.range ι.toLinearMap
  obtain ⟨b, rfl⟩ : b ∈ P := (Submodule.Quotient.mk_eq_zero P).1 <| IsCont.krull (fg.map P.mkQ) fun k => by
    obtain ⟨_, ⟨f, rfl⟩, m⟩ := h k
    rw [ringJacobson_eq_maximalIdeal, ← Submodule.map_smul'']
    exact ⟨_, m, (map_sub _ _ _).trans (sub_eq_self.2 ((Submodule.Quotient.mk_eq_zero P).2 ⟨φ f, rfl⟩))⟩
  refine Exists.imp (fun _ => congrArg ι) (CA.chevalley_closed φ (fun k : ℕ => (maximalIdeal A ^ k).map (algebraMap A B))
    (Antitone.directed_ge fun _ _ l => Ideal.map_mono (Ideal.pow_le_pow_right l)) (bot_unique fun x m => ?_) (fun k => ?_) b fun k => ?_)
  · exact IsHausdorff.haus (I := maximalIdeal A) inferInstance x fun k => by rw [SModEq.zero, Ideal.smul_top_eq_map]; exact Ideal.mem_iInf.1 m k
  · refine Ideal.exists_pow_le_of_le_radical_of_fg (fun f m => ?_) (IsNoetherian.noetherian _)
    rw [← Ideal.comap_radical, Ideal.mem_comap, ← sub_add_cancel (φ f) (algebraMap A B (ψ f))]
    exact add_mem (Ideal.radical_mono bot_le (nil f)) ⟨k, by rw [← map_pow]; exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow (map_nonunit ψ f m) k)⟩
  · obtain ⟨j, ar⟩ := IsCont.artinRees (maximalIdeal A) fg P k
    obtain ⟨_, ⟨f, rfl⟩, m⟩ := h j
    have := ar _ m ⟨b - φ f, map_sub ι _ _⟩
    rw [show P = _ from LinearMap.range_eq_map _, ← Submodule.map_smul'', Ideal.smul_top_eq_map] at this
    obtain ⟨y, m, e⟩ := this
    exact ⟨f, inj (e.trans (map_sub ι b (φ f)).symm) ▸ m⟩

variable [IsLocalRing R] [IsArtinianRing R]

theorem Def.closed (hp : (p : R) ∈ maximalIdeal R) {ψ : MvPowerSeries (Fin r) ℤ_[p] →+* A} [IsLocalHom ψ] {φ}
    (h : Def (maximalIdeal R) ((algebraMap A R).comp ψ) φ) : Closed A φ.range := by
  obtain ⟨B, _, _, _, ι, c, inj, e⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Module.Finite A B) (ι : B →ₐ[A] R) (c : Fin r → B),
      Injective ι ∧ ∀ k, ι (c k) = φ (.X k) :=
    ⟨Algebra.adjoin A (.range fun k => φ (.X k)), inferInstance, inferInstance, Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
      (Set.forall_mem_range.2 fun k => (ResiduallyTrivialModel.nil_of_mem (h.2 (.X k))).elim fun j e =>
        ⟨_, (Polynomial.monic_X_sub_C (ψ (.X k))).pow j, by simpa [Polynomial.eval₂_pow] using e⟩),
      Subalgebra.val _, fun k => ⟨_, Algebra.subset_adjoin ⟨k, rfl⟩⟩, Subtype.val_injective, fun _ => rfl⟩
  have := IsNoetherianRing.of_finite A B
  have nil : (maximalIdeal R).comap ι.toRingHom ≤ nilradical B := fun x m => (IsNilpotent.map_iff inj).1 (ResiduallyTrivialModel.nil_of_mem m)
  obtain ⟨g, ⟨d, v⟩, -⟩ := existsUnique_def _ (complete_nil ((Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).2 nil))
    (by rwa [Ideal.mem_comap, map_natCast]) ((algebraMap A B).comp ψ) c fun k => by simpa [e] using h.2 (.X k)
  have d' := d.map ι.toRingHom le_rfl
  rw [← RingHom.comp_assoc, show ι.toRingHom.comp (algebraMap A B) = _ from ι.comp_algebraMap] at d'
  rw [(existsUnique_def _ inferInstance hp _ _ fun k => h.2 (.X k)).unique ⟨h, fun _ => rfl⟩ ⟨d', by simp [v, e]⟩]
  have : CA.IsCNL ℤ_[p] := {}
  have : CA.IsCNL (MvPowerSeries (Fin r) ℤ_[p]) := {}
  exact closed_of_finite ι inj ψ g fun f => nil (d.2 f)

theorem isNilpotent_ot_of_residue_diag_eq_zero {t : Fin n → R} (ht : ∀ j, t j ∈ maximalIdeal R) {y : Mat n R} (h : ∀ i, residue R (y i i) = 0) : IsNilpotent (Ot.of t y) := by
  have e : ((toMat t y).charpoly - .X ^ (n + 1)).map (residue R) = 0 := by
    rw [Polynomial.map_sub, ← Matrix.charpoly_map, Matrix.charpoly_of_upperTriangular]
    · simp [toMat_apply, h]
    · intro i k (l : k < i)
      simp [toMat_apply, wt_update t (j := ⟨k, by omega⟩) (i := i) (m := k) ⟨le_rfl, l⟩, (residue_eq_zero_iff _).2 (ht _)]
  have : IsNilpotent ((toMat t y).charpoly - .X ^ (n + 1)) := Polynomial.isNilpotent_iff.2 fun i =>
    ResiduallyTrivialModel.nil_of_mem ((residue_eq_zero_iff _).1 (by rw [← Polynomial.coeff_map, e, Polynomial.coeff_zero]))
  simpa [Ot.aeval_charpoly] using this.map (Polynomial.aeval (Ot.of t y))

variable {E : ImagQuad p} {F : Fld E} {S : F.Lev} {Q : GPt F n R}

theorem mat_pKer (hp : (p : A) ∈ maximalIdeal A) (fl : IsFlagged S A Q) (ht : ∀ j, Q.t j ∈ maximalIdeal R)
    (diag : ∀ g i, ∃ a, a - 1 ∈ maximalIdeal A ∧ Q.χ i g - algebraMap A R a ∈ maximalIdeal R) (g : F.G) (m : ↑g ∈ pKer S) : Q.mat g = 1 := by
  let _ : Algebra A (Ot Q.t) := Algebra.compHom _ (algebraMap A R)
  have : IsScalarTower A R (Ot Q.t) := .of_algebraMap_eq' rfl
  have mul (i) (x y : Mat n R) : residue R (triangularAlgebraMul Q.t x y i i) = residue R (x i i) * residue R (y i i) := by
    simp [orderMul_apply, map_cst, show residue R ∘ Q.t = 0 from funext fun j => (residue_eq_zero_iff _).2 (ht j), cst_zero, ← le_antisymm_iff]
  let π (i) : Ot Q.t →ₐ[R] ResidueField R := .ofLinearMap (Algebra.linearMap R _ ∘ₗ Matrix.entryLinearMap R R i i ∘ₗ (Ot.of Q.t).symm.toLinearMap) (by simp) (mul i)
  have c : IsCont A fun g => (Q.x g).y := IsCont.pi fun i => IsCont.pi (fl.cont_y i)
  have : (Q.x g).y = 1 := eq_one_of_pKer (S := S) hp (B := Ot Q.t) ⟨⟨fun g => Ot.of Q.t (Q.x g).y, congrArg El.y fl.one⟩, fun a b => congrArg El.y (fl.mul a b)⟩
    (c.map ((Ot.of Q.t).toLinearMap.restrictScalars A)) (fun g m => congrArg El.y (fl.unr g m)) (fun i => (π i).restrictScalars A) (fun _ => isNilpotent_ot_of_residue_diag_eq_zero ht)
    (fun i g => (diag g i).elim fun a h => ⟨_, h.1, by rw [map_sub, map_one, add_sub_cancel]; exact Ideal.Quotient.eq.2 h.2⟩) m
  rw [GPt.mat, this, toMat_one]
end

variable {E : ImagQuad p} {F : Fld E} {S : F.Lev}

variable (A S n) in
theorem exists_frobs : ∃ (r : ℕ) (w : Fin r → Place p) (g : Fin r → F.G) (i : Fin r → ℕ), (∀ k, w k ∉ S ∧ (w k).IsFrob F.G (g k)) ∧
    ∀ {R : Type} [CommRing R] [Algebra A R] (ρ : MatRep F.G (Fin (n + 1)) R) (C : Subring R), ρ.Cont A → (∀ g : F.G, ↑g ∈ pKer S → ρ g = 1) → Closed A C →
      (∀ k, (ρ (g k)).charpolyRev.coeff (i k) ∈ C) → ∀ g, (ρ g).trace ∈ C := by
  obtain ⟨s, a, top⟩ := exists_gens S
  obtain ⟨L, sh⟩ := trace_mem_closure s (n + 1)
  obtain ⟨r, v, hv⟩ := ((List.finite_length_le (Fin s) L).prod (Set.finite_le_nat (n + 1))).fin_embedding
  choose w _ nm g fr ker using fun k => exists_frobIs S ((v k).1.map a).prod.2
  have mem (k) : g k ∈ F.G := by first | exact (fr k).mem | exact (fr k).mem.2 | exact (fr k).1.2 | exact (fr k).1
  refine ⟨r, w, fun k => ⟨g k, mem k⟩, fun k => (v k).2, fun k => ⟨nm k, fr k⟩, fun ρ C c one cl h x => ?_⟩
  have : IsClosed {g | (ρ g).trace ∈ C} := by
    obtain ⟨N, fg, -, e⟩ : IsCont A fun g => (ρ g).trace := .sum _ fun i _ => c i i
    rw [ringJacobson_eq_maximalIdeal] at e
    exact isClosed_iff_frequently.2 fun g f => cl N fg _ fun k => (f.and_eventually (e k g)).exists.elim fun _ h => ⟨_, h.1, sub_mem_comm_iff.1 h.2⟩
  rw [← ((pKer S).subgroupOf F.G).closure_eq, ← Subgroup.closure_union] at top
  refine closure_minimal (fun y m => ?_) this ((closure_submonoidClosure_eq_closure_subgroupClosure _).ge (top.ge (Subgroup.mem_top x)))
  obtain ⟨l, e⟩ : ∃ l : List (Fin s), ρ y = (l.map (ρ ∘ a)).prod := by
    induction m using Submonoid.closure_induction with
    | mem y m => obtain ⟨i, rfl⟩ | m := m; exacts [⟨[i], by simp⟩, ⟨[], one y m⟩]
    | one => exact ⟨[], map_one ρ⟩
    | mul _ _ _ _ a b => exact a.elim fun l a => b.elim fun l' b => ⟨l ++ l', by simp [a, b]⟩
  rw [Set.mem_setOf, e]
  refine Subring.closure_le.2 ?_ (sh _ l)
  rintro _ ⟨l, i, le, le', rfl⟩
  obtain ⟨k, e⟩ := hv.ge (Set.mk_mem_prod le le')
  have o := congrArg (ρ ((v k).1.map a).prod * ·) (one (((v k).1.map a).prod⁻¹ * ⟨g k, mem k⟩) (ker k))
  simp only [← map_mul, mul_inv_cancel_left, mul_one] at o
  simpa only [o, e, map_list_prod, List.map_map, SetLike.mem_coe] using h k

variable {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {Ξ : S.BoundedMeasures 𝔰} {γ : 𝔾 p → ℤ_[p]} {f : 𝔾 p → ℤ}
  {x : Pt O (S.Tor (n + 1)) R} (P : Th.ComplexesTheorems) [IsLocalRing R]

theorem exists_quot {I : Ideal R} (le : I ≤ maximalIdeal R) : ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (q : R →+* B), IsLocalHom q ∧ Surjective q ∧ RingHom.ker q = I := by
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top le)
  have su := Ideal.Quotient.mk_surjective (I := I)
  exact ⟨R ⧸ I, inferInstance, .of_surjective' _ su, _, .of_surjective _ su, su, I.mk_ker⟩

include P

theorem hecke_map (L : S.Large) (hx : Th.IsPointOfSheet x) {B : Type} [CommRing B] [IsLocalRing B] {q : R →+* B} (on : Th.IsPointOfSheet (x.map q)) {w} (nm : w ∉ S) :
    Th.hecke (x.map q) (F.prime w) = (Th.hecke x (F.prime w)).map q := (P.atLevel L n).hecke_map x q hx.near on w nm

theorem hecke_eis (L : S.Large) (hx : Th.IsPointOfSheet x) {w} (nm : w ∉ S) {g : F.G} (fr : w.IsFrob F.G g) (i) :
    ∃ a ∈ maximalIdeal (S.𝔸 O (n + 1)), (Th.hecke x (F.prime w) - (1 - .X) ^ (n + 1)).coeff i - x a ∈ (S.eis O _).map x := by
  obtain ⟨B, _, _, q, _, -, e⟩ := exists_quot (Ideal.map_le_iff_le_comap.2 hx.near.seed.eis_le)
  have le : S.eis O _ ≤ RingHom.ker (x.map q) := fun a m => e.ge (Ideal.mem_map_of_mem x m)
  have on := P.on_map L hx (g := q) (.of_nilpotent (k := 1) (by rw [Pt.centre_map]; exact hx.near.seed) ((Ideal.pow_le_self one_ne_zero).trans le))
  have h := P.hecke_sums L on (fun i => (le_sup_of_le_right (le_iSup _ i)).trans le) nm fr
  rw [hecke_map P L hx on nm] at h
  have key {A : Type} [CommRing A] [IsLocalRing A] (x : A →+* R) (c : Fin (n + 1) → A) (m : ∀ i, c i - 1 ∈ maximalIdeal A) {H : Polynomial R}
      (h : H.map q = ∏ i, (1 - .C (q (x (c i))) * .X)) : ∃ a ∈ maximalIdeal A, (H - (1 - .X) ^ (n + 1)).coeff i - x a ∈ RingHom.ker q := by
    have m (i) : residue A (c i) = 1 := Ideal.Quotient.eq.2 (m i)
    refine ⟨(∏ i, (1 - .C (c i) * .X) - (1 - .X) ^ (n + 1) : Polynomial A).coeff i, ?_, ?_⟩
    · rw [← residue_eq_zero_iff, ← Polynomial.coeff_map]; simp [Polynomial.map_prod, m]
    · simp only [RingHom.sub_mem_ker_iff, ← Polynomial.coeff_map]; simp [Polynomial.map_prod, h]
  exact e ▸ key x _ (fun i => Lo.of_sub_one (S.glob i (S.toCl g))) h

variable (hC : Th.Carries S n)
include hC

theorem exists_pt [IsArtinianRing R] (hx : Th.IsPointOfSheet x) (h : IsChainPt x.centre) :
    ∃ Q : GPt F n R, Q.Above x ∧ Th.Matches x Q ∧ letI := x.toAlgebra; IsFlagged S (S.𝔸 O (n + 1)) Q := by
  have : CA.IsCNL R := {}
  choose a a0 a1 using h.seed.exists_isT h.large
  have ch := h.chain
  obtain ⟨Q, ab, mt, -, fl⟩ := hC x hx ch (fun j => a j.succ) fun j => ⟨a0 _, (a1 _).2 _ Fin.castSucc_lt_succ (ch _ _ rfl)⟩
  obtain ⟨k, e⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  exact ⟨Q, ab, mt, fl (.id R) k fun a m => e.le (Ideal.le_comap_pow x k (Ideal.pow_right_mono h.seed.eis_le k m))⟩

set_option maxHeartbeats 800000 in
theorem mass_mem (h : IsSelmer Th Ξ) (hγ : Axis S γ) (hf : IsTestFn S f) (hx : Th.IsPointOfSheet x) (hs : x.centre ≤ 𝔰) (j) :
    ∃ (r : ℕ) (w : Fin r → Place p) (i : Fin r → ℕ) (φ : _), Th.IsSubst x w i φ ∧ mass S γ j f Ξ x ∈ φ.range := by
  have L := h.seed.large
  have : CA.IsCNL (S.𝔸 O (n + 1)) := {}
  obtain ⟨X, _, _, y, sh, cy, frac, un⟩ := h.seed.exists_sheet P
  obtain ⟨on, _, -⟩ := sh.spec P L
  obtain ⟨r, w, g, i, fr, tr⟩ := exists_frobs n (S.𝔸 O (n + 1)) S
  choose a ma ha using fun k => hecke_eis P L on (fr k).1 (fr k).2 (i k)
  obtain ⟨ψ, _, eψ⟩ := exists_local (p := p) a ma
  have le : (S.eis O _).map y ≤ maximalIdeal X := Ideal.map_le_iff_le_comap.2 on.near.seed.eis_le
  have hp : (p : X) ∈ (S.eis O _).map y := map_natCast y p ▸ Ideal.mem_map_of_mem y (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  obtain ⟨φ, ⟨d, v⟩, -⟩ := existsUnique_def _ on.near.complete hp (y.comp ψ) (fun k => (Th.hecke y (F.prime (w k)) - (1 - .X) ^ (n + 1)).coeff (i k))
    fun k => by rw [RingHom.comp_apply, eψ]; exact ha k
  have sub {B : Type} [CommRing B] [IsLocalRing B] {q : X →+* B} (o : Th.IsPointOfSheet (y.map q)) : Th.IsSubst (y.map q) w i (q.comp φ) :=
    ⟨fun k => (fr k).1, fun k => by rw [RingHom.comp_apply, v, ← Polynomial.coeff_map, hecke_map P L on o (fr k).1]; simp,
      fun f => ⟨ψ f, (d.map q (Ideal.map_le_iff_le_comap.1 (Ideal.map_map y q).le)).2 f⟩⟩
  have mm {B : Type} [CommRing B] [IsLocalRing B] {q : X →+* B} (o : Th.IsPointOfSheet (y.map q)) : mass S γ j f Ξ (y.map q) = q (mass S γ j f Ξ y) := by
    have := on.near.over cy.le
    have := o.near.over ((y.centre_map_le q).trans cy.le)
    have := h.reduces
    have := h.seed.seed
    have := h.seed
    have : S.DeepLE S := ⟨le_rfl, fun _ a b => (b a).elim⟩
    apply mass_map <;> assumption
  suffices mass S γ j f Ξ y ∈ φ.range by
    obtain ⟨q, rfl, -⟩ := un R x hx hs
    exact ⟨r, w, i, _, sub hx, this.imp fun _ e => (congrArg q e).trans (mm hx).symm⟩
  refine mem_of_forall φ fun k => ?_
  obtain ⟨B, _, _, q, _, su, e⟩ := exists_quot (Ideal.pow_le_self (I := maximalIdeal X) k.succ_ne_zero)
  have := isNoetherianRing_of_surjective _ _ q su
  have : IsArtinianRing B := (isArtinianRing_iff_isNilpotent_maximalIdeal B).2 ⟨k + 1, by
    rw [← map_maximalIdeal_of_surjective q su, ← Ideal.map_pow]; exact (Ideal.map_eq_bot_iff_le_ker q).2 e.ge⟩
  have c : (y.map q).centre = 𝔰 := by rw [Pt.centre_map, cy]
  have o := P.on_map L on (g := q) (.of_complete (c ▸ h.seed.seed))
  suffices mass S γ j f Ξ (y.map q) ∈ (q.comp φ).range from this.imp fun _ h => e.le ((RingHom.sub_mem_ker_iff q).2 (h.trans (mm o)))
  obtain ⟨Q, ab, mt, fl⟩ := exists_pt P hC o (c ▸ h.seed)
  let _ := (y.map q).toAlgebra
  have cl := Def.closed (ψ := ψ) (map_natCast q p ▸ map_nonunit q _ (le hp)) (d.map q (J := maximalIdeal B) (le.trans (map_nonunit q)))
  obtain ⟨N, fg, lim⟩ := mass_limit P h hγ hf o c (su.forall.2 fun b => (frac b (k + 1)).imp fun c => .imp id (.imp fun a m =>
    (map_mul q _ _).symm.trans ((RingHom.sub_mem_ker_iff q).1 (e.ge (Ideal.pow_right_mono le _ m))))) ab j fl
  obtain ⟨ρ, rep, eρ⟩ := ArtinianPointMasses.exists_rep (Lo.p_mem_max (p := p)) fl
  refine cl N fg _ fun k => (lim k).imp fun _ => .imp (fun m => (AddSubgroup.closure_le (q.comp φ).range.toAddSubgroup).2 (Set.range_subset_iff.2 fun u => ?_) m) id
  rw [← eρ]
  refine tr ρ _ rep.cont (fun g m => (eρ g).trans (mat_pKer (Lo.p_mem_max (p := p)) fl ab.t_mem
    (fun g i => ⟨_, Lo.of_sub_one (S.glob i (S.toCl g)), ab.diag g i⟩) g m)) cl (fun k => ⟨.X k + ((1 - .X) ^ (n + 1) : Polynomial _).coeff (i k), ?_⟩) u
  rw [map_add, (sub o).var, eρ, mt _ (fr k).1 _ (fr k).2, ← Polynomial.coeff_map]
  simp

end ArtinAllFields.EisensteinLadder.PowerSumMasses.PowerSumSubstitution
