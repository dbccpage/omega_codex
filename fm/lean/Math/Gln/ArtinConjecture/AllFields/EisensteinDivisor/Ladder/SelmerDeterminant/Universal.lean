import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant.Representations
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant.DeterminantLimits
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Measure
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Chart
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EisensteinLadder.DeterminantLimits
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinSoluble ArtinSoluble.Net ArtinSoluble.Model IsLocalRing Iwasawa Fld.Lev
attribute [local simp] flaggedMatrixRep_apply
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))}

theorem exists_base (P : Th.ComplexesTheorems) (h : IsChainPt 𝔰) :
    ∃ (X : Type) (_ : CommRing X) (_ : IsLocalRing X) (_ : IsNoetherianRing X) (x : Pt O (S.Tor (n + 1)) X),
      Th.IsPointOfSheet x ∧ x.centre = 𝔰 ∧
      ∀ (C : Type) [CommRing C] (u : Pt O (S.Tor (n + 1)) C), S.Over 𝔰 u →
        ∃ (J : Ideal C) (g : X →+* C ⧸ J), x.map g = u.map (Ideal.Quotient.mk J) ∧
          ∀ (R : Type) [CommRing R] [IsLocalRing R] (f : C →+* R), Th.IsPointOfSheet (u.map f) → J ≤ RingHom.ker f := by
  obtain ⟨B, _, _, x, hx, k⟩ := h.seed.exists_along
  have := k.noetherian
  have near : S.Near x := ⟨k.complete, by rw [show x.centre = 𝔰 from k.comap]; exact h.seed⟩
  have ne : Th.sheet x ≠ ⊤ := P.sheet_ne_top h.large near
  have : Nontrivial (B ⧸ Th.sheet x) := Ideal.Quotient.nontrivial_iff.2 ne
  have : IsLocalRing (B ⧸ Th.sheet x) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk (Th.sheet x)) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have near' : S.Near (x.map (Ideal.Quotient.mk (Th.sheet x))) :=
    near.map_finite (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
  refine ⟨_, _, inferInstance, inferInstance, x.map (Ideal.Quotient.mk (Th.sheet x)),
    (P.on_map_iff h.large near near').2 Ideal.mk_ker.ge, (Pt.centre_map x _).trans k.comap, fun C _ u hu => ?_⟩
  obtain ⟨g₀, e, -⟩ := k.lift C u hu.complete hu.isUnit
  refine ⟨(Th.sheet x).map g₀, Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp g₀)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem g₀ ha)), ?_, fun R _ _ f hf => ?_⟩
  · rw [e]; rfl
  · have e' : u.map f = x.map (f.comp g₀) := by rw [e]; rfl
    rw [e'] at hf
    exact Ideal.map_le_iff_le_comap.2 ((P.on_map_iff h.large near hf.near).1 hf)

theorem exists_hat (P : Th.ComplexesTheorems) (hC : Th.Carries S n) (h : IsChainPt 𝔰) {X : Type} [CommRing X] [IsLocalRing X]
    [IsNoetherianRing X] (x : Pt O (S.Tor (n + 1)) X) (hx : Th.IsPointOfSheet x) (hs : x.centre = 𝔰) :
    ∃ (Y : Type) (_ : CommRing Y) (_ : Algebra X Y) (_ : Module.FaithfullyFlat X Y) (Q : GPt F n Y),
      (∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → (Q.mat φ).charpolyRev = (Th.hecke x (F.prime w)).map (algebraMap X Y)) ∧
      ∀ {R : Type} [CommRing R] (g : Y →+* R) (k : ℕ), S.eis O _ ^ k ≤ RingHom.ker ((x.map (algebraMap X Y)).map g) →
        letI := ((x.map (algebraMap X Y)).map g).toAlgebra; IsFlagged S (S.𝔸 O (n + 1)) (Q.map g) := by
  let Y := AdicCompletion (maximalIdeal X) X
  have : CA.IsCNL Y := {}
  have : IsLocalHom (algebraMap X Y) := ((local_hom_TFAE (algebraMap X Y)).out 1 3).2 (AdicCompletion.maximalIdeal_eq_map (R := X)).ge
  have : Module.FaithfullyFlat X Y := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have c : (x.map (algebraMap X Y)).centre = 𝔰 := by rw [Pt.centre_map, hs]
  have co : IsAdicComplete ((S.eis O _).map (x.map (algebraMap X Y))) Y :=
    CA.isAdicComplete_of_le (I := maximalIdeal Y) (Ideal.map_le_iff_le_comap.2 (h.seed.eis_le.trans_eq c.symm))
      (IsNoetherian.noetherian _)
  have hy : Th.IsPointOfSheet (x.map (algebraMap X Y)) := P.on_map h.large hx ⟨co, c ▸ h.seed⟩
  choose a a0 a1 using hy.near.seed.exists_isT h.large
  have ch := (h.of_le hy.near.seed c.le).chain
  obtain ⟨Q, -, mt, -, fl⟩ := hC _ hy ch (fun j => a j.succ) fun j => ⟨a0 _, (a1 _).2 _ Fin.castSucc_lt_succ (ch _ _ rfl)⟩
  refine ⟨Y, _, inferInstance, this, Q, fun w hw φ hφ => ?_, fun g k hk => fl g k hk⟩
  rw [← mt w hw φ hφ, (P.atLevel h.large n).hecke_map x _ hx.near hy w hw]

section
variable (T)
def uc : F.G →* Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup) :=
  (of O).comp ((MonoidHom.inr (S.Tor (n + 1)) T.LevelClassGroup).comp T.toCl.toMonoidHom)
end

theorem universalCharacter_apply₂ {R : Type} [CommRing R] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R) (g : F.G) :
    y (uc T g) = (y.snd.chr (T.toCl g) : R) := by
  simp [uc, Pt.snd, Pt.chr_pull, Pt.coe_chr]

variable {X Y Q : Type} [CommRing X] [CommRing Y] [Algebra X Y] [CommRing Q] [Algebra X Q]
  [Algebra (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) Q] [SMulCommClass X (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) Q]

theorem exists_star (le : S.DeepLE T) {x : Pt O (S.Tor (n + 1)) X} (P : GPt F n Y)
    (fl : ∀ {R : Type} [CommRing R] (g : Y →+* R) (k : ℕ), S.eis O _ ^ k ≤ RingHom.ker ((x.map (algebraMap X Y)).map g) →
      letI := ((x.map (algebraMap X Y)).map g).toAlgebra; IsFlagged S (S.𝔸 O (n + 1)) (P.map g))
    (e : x.map (algebraMap X Q) = Pt.fst (algebraMap (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) Q))
    (k : ℕ) (nil : S.eis O _ ^ k ≤ RingHom.ker (x.map (algebraMap X Q))) :
    ∃ ρ : MatRep F.G (Fin (n + 1)) (Q ⊗[X] Y), ρ.IsRep (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) T.set ∧
      ∀ g, ρ g = algebraMap (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (Q ⊗[X] Y) (uc T g) •
        (P.mat g).map (Algebra.TensorProduct.includeRight : Y →ₐ[X] Q ⊗[X] Y) := by
  let i : Y →+* Q ⊗[X] Y := (Algebra.TensorProduct.includeRight : Y →ₐ[X] Q ⊗[X] Y).toRingHom
  let z : Pt O (S.Tor (n + 1) × T.LevelClassGroup) (Q ⊗[X] Y) := algebraMap _ _
  have ei : (x.map (algebraMap X Y)).map i = z.fst := by
    have e₁ : (x.map (algebraMap X Y)).map i = (x.map (algebraMap X Q)).map (algebraMap Q (Q ⊗[X] Y)) := by
      refine RingHom.ext fun μ => ?_
      show i (algebraMap X Y (x μ)) = algebraMap X Q (x μ) ⊗ₜ[X] (1 : Y)
      rw [show i (algebraMap X Y (x μ)) = algebraMap X (Q ⊗[X] Y) (x μ) from AlgHom.commutes _ _]
      rfl
    rw [e₁, e]; rfl
  have fl₀ := fl i k (by
    rw [ei]
    refine nil.trans ?_
    rw [e]
    intro μ hμ
    simp only [RingHom.mem_ker] at hμ ⊢
    show algebraMap Q (Q ⊗[X] Y) (Pt.fst (algebraMap _ Q) μ) = 0
    rw [hμ, map_zero])
  let alg₀ := ((x.map (algebraMap X Y)).map i).toAlgebra
  have fl' : IsFlagged S (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (P.map i) :=
    IsFlagged.map (push O (ContinuousMonoidHom.inl (S.Tor (n + 1)) T.LevelClassGroup)).toRingHom
      (jacobson_le (O := O) (ContinuousMonoidHom.inl (S.Tor (n + 1)) T.LevelClassGroup)) (.id _) (fun μ => by
        show (x.map (algebraMap X Y)).map i μ = _
        rw [ei]; rfl) fl₀
  let χ : T.LevelClassGroup →* (Q ⊗[X] Y)ˣ := z.snd.chr
  have hu (g : F.G) : (χ (T.toCl g) : Q ⊗[X] Y) = algebraMap _ _ (uc T g) := (universalCharacter_apply₂ z g).symm
  have hp : (p : Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) ∈ maximalIdeal _ := PComplete.mem_maximalIdeal p _
  refine ⟨_, isRep_twist (isRep_flaggedMatrixRep hp fl') le.le χ (by
    convert isCont_chr z (ContinuousMonoidHom.inr (S.Tor (n + 1)) T.LevelClassGroup) using 1
    exact congrArg (fun a : Algebra (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (Q ⊗[X] Y) => a.toModule) (Algebra.algebra_ext _ _ fun _ => rfl)), fun g => ?_⟩
  rw [show (P.mat g).map (Algebra.TensorProduct.includeRight : Y →ₐ[X] Q ⊗[X] Y) = (P.mat g).map i from rfl, GPt.mat,
    map_toMat]
  simp [hu, GPt.map]
  rfl

theorem coeff_mem {A R : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] {ρ : MatRep F.G (Fin (n + 1)) R}
    (hρ : ρ.IsRep A T.set) (L : Subalgebra A R)
    (H : ∀ w ∉ T, ∀ φ : F.G, w.IsFrob F.G φ → ∀ k, (ρ φ).charpolyRev.coeff k ∈ L) (g : F.G) (k : ℕ) :
    (ρ g).charpolyRev.coeff k ∈ L := by
  obtain ⟨q, o, -, -, nm, e, -⟩ := chebotarev T.isLevel.1 g.2 Set.countable_empty
  let φ : F.G := ⟨q.φ, o.isFrob.mem⟩
  have hk : ((g⁻¹ * φ : F.G) : 𝔾 p) ∈ ramKer F.K T.set := e
  rw [show ρ g = ρ φ by rw [← mul_inv_cancel_left g φ, map_mul, hρ.ramKer T.isLevel.stable hk, mul_one]]
  exact H q.w (by simpa using nm 1) φ o.isFrob k

theorem exists_lim_sup {C : Type} [CommRing C] {I J : Ideal C} [IsAdicComplete I C] (e : ℕ → C)
    (h : ∀ k, e (k + 1) - e k ∈ J ⊔ I ^ (k + 1)) : ∃ d, ∀ k, d - e k ∈ J ⊔ I ^ (k + 1) := by
  choose a ha b hb ab using fun k => Submodule.mem_sup.1 (h k)
  let s : ℕ → C := fun k => e 0 + ∑ i ∈ Finset.range k, b i
  have succ (l) : s (l + 1) = s l + b l := (congrArg (e 0 + ·) (Finset.sum_range_succ b l)).trans (add_assoc _ _ _).symm
  have hs : ∀ k, s k - e k ∈ J := fun k => by
    induction k with
    | zero => simp [s]
    | succ k ih =>
      have : s (k + 1) - e (k + 1) = s k - e k - a k := by
        rw [succ]; linear_combination ab k
      exact this ▸ sub_mem ih (ha k)
  obtain ⟨d, hd⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I C) (f := s) fun {m n} le => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    induction le with
    | refl => simp
    | step le ih =>
      rw [show ∀ l, s m - s (l + 1) = s m - s l - b l from fun l => by rw [succ]; ring]
      exact sub_mem ih (Ideal.pow_le_pow_right (Nat.le_succ_of_le le) (hb _))
  refine ⟨d, fun k => ?_⟩
  have := hd (k + 1)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  rw [show d - e k = (s k - e k) + (b k - (s (k + 1) - d)) by rw [succ]; ring]
  exact add_mem (Submodule.mem_sup_left (hs k)) (Submodule.mem_sup_right (sub_mem (hb k) this))

theorem charpolyRev_diag {R : Type} [CommRing R] (χ : Fin (n + 1) → F.G →* R) (g : F.G) :
    ((diagRep χ) g).charpolyRev = ∏ i, (1 - Polynomial.C (χ i g) * Polynomial.X) := by
  have : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial R)) -
      (Polynomial.X : Polynomial R) • ((diagRep χ) g).map Polynomial.C =
      Matrix.diagonal fun i => 1 - Polynomial.C (χ i g) * Polynomial.X := by
    ext i j
    by_cases e : i = j
    · subst e; simp [diagRep, Polynomial.X_mul_C]
    · simp [diagRep, e]
  rw [Matrix.charpolyRev, this, Matrix.det_diagonal]

theorem exists_diag (le : S.DeepLE T) : ∃ χ : Fin (n + 1) → F.G →* Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup),
    (∀ i g, χ i g = of O (S.glob i (S.toCl g), T.toCl g)) ∧
    (diagRep χ).IsRep (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) T.set ∧
    ∀ (H : Subgroup F.G) (σ : Type) [Fintype σ] [DecidableEq σ] (D : Stage H → Matrix σ σ (MonoidAlgebra ℤ F.G)) (u),
      (Eqns.symbol (inertiaOff F.G T.set) (T.set \ E.P)).IsModel p D u → H ≤ MonoidHom.ker (diagRep χ) →
      ∃ c : (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup))ˣ, ((diagRep χ).limMat (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (stages H) D).det =
        c * ∏ i, ((Pt.univ O (S.Tor (n + 1) × T.LevelClassGroup)).pull (mulTw le.le i)).zp T.zeta := by
  have : CA.IsCNL ℤ_[p] := {}
  have : CA.IsCNL (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) := {}
  have hl (g : F.G) : lower le.le (T.toCl g) = S.toCl g := congrArg S.toCl (Subtype.ext (by simp))
  let χ : Fin (n + 1) → F.G →* Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup) := fun i =>
    (of O).comp ((mulTw le.le i).toMonoidHom.comp T.toCl.toMonoidHom)
  let j : Fin (n + 1) → Iwasawa ℤ_[p] T.LevelClassGroup →+* Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup) := fun i =>
    ((Pt.univ O (S.Tor (n + 1) × T.LevelClassGroup)).pull (mulTw le.le i)).zp
  have hj (i) : IsLocalHom (j i) := by
    refine ((local_hom_TFAE (j i)).out 1 3).2 (Ideal.map_le_iff_le_comap.2 fun μ hμ => ?_)
    intro u
    apply hμ
    rw [← isUnit_map_iff (aug ℤ_[p] T.LevelClassGroup)]
    by_contra hn
    obtain ⟨c, e⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.mem_nonunits.1 hn)
    have := u.map (aug O (S.Tor (n + 1) × T.LevelClassGroup))
    simp only [j, Pt.zp, Pt.univ, Pt.pull, RingHom.coe_comp, Function.comp_apply] at this
    simp [e] at this
    exact PComplete.mem_maximalIdeal p O this.1
  let r : Fin (n + 1) → MatRep F.G Unit (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) := fun i =>
    .ofChar ((univChar O _).comp ((mulTw le.le i).toMonoidHom.comp T.toCl.toMonoidHom))
  have hr (i g) : r i g () () = χ i g := by simp [r, χ]
  have sel (i) := C.selIdeal_eq (W := ℤ_[p]) (A := Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (R := Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup))
    F.le T.isLevel (j i) (hj i) (ρ := r i) fun g => by simp [hr, χ, j, Pt.zp, Pt.univ, Pt.pull]
  have hd : (diagRep χ).IsRep (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) T.set :=
    ⟨PComplete.mem_maximalIdeal p _, fun a b => by
      by_cases e : a = b
      · subst e; simpa [diagRep, hr] using (sel a).1.cont () ()
      · simpa [diagRep, e] using IsCont.const (A := Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (0 : Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)),
     fun g hg => Matrix.ext fun a b => by
      by_cases e : a = b
      · subst e; simpa [diagRep, hr] using congr($((sel a).1.unr g hg) () ())
      · simp [diagRep, e]⟩
  refine ⟨χ, fun i g => by simp [χ, mulTw, hl], hd, fun H σ _ _ D u hD hH => ?_⟩
  have hZ := Selmer.balanced_xi F.le T.isLevel
  have key (i) : ∃ c : (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup))ˣ,
      ((r i).limMat (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) (stages H) D).det = c * j i T.zeta := by
    have le' : H ≤ MonoidHom.ker (r i) := fun g hg => Matrix.ext fun _ _ => by
      simpa [diagRep, hr] using congr($(hH hg) i i)
    have := (hZ.selIdeal_eq_lim hD (sel i).1 le').symm.trans (sel i).2
    obtain ⟨c, e⟩ := (AdicCompletionLimits.associated_iff.2 this).symm
    exact ⟨c, by rw [← e, mul_comm]; rfl⟩
  choose c hc using key
  refine ⟨∏ i, c i, ?_⟩
  rw [limDet_diag χ r hr hd.cont (fun i => (sel i).1.cont) hd.p_mem, Units.coe_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hc i

end ArtinAllFields.EisensteinLadder.DeterminantLimits
