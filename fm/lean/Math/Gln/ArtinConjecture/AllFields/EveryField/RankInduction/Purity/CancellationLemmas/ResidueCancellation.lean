import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.MeasureSubstitution
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open IsLocalRing Gal Function ArtinSoluble.CA
open MC (𝔸 co measureRingMap glob)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool} {κ : 𝔷.Kind}
  {k B B' ι ι' : Type} [Field k] [CommRing B] [IsCNL B] [CommRing B'] [IsCNL B'] [Fintype ι] [Fintype ι']
  {R V X : Type} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup X]
namespace CancellationLemmas₂
open ZetaOperatorFamily (Times)

def inc (𝔷 : ZetaOperatorFamily 𝔱) (r S) (l : (𝔷.zetaAlphabet true S).L) : (𝔷.zetaAlphabet r S).L := ⟨l.1, l.2.le, fun _ => l.2.reg rfl, l.2.letter⟩

theorem times_map {k' : Type} [Field k'] (ω : k →+* k') {g : C.𝕋₃ (OO W) D.K →+* k} {a a' c : (𝔷.zetaAlphabet r S).L → k} (h : Times u g a a' c) :
    Times u (ω.comp g) (fun l => ω (a l)) (fun l => ω (a' l)) fun l => ω (c l) := by
  obtain ⟨B, _, _, q, _, φ, su, -, rfl, H⟩ := of_times h
  refine times_of (φ := ω.comp φ) su fun κ T => ?_
  obtain ⟨m, x, x', μ, μ', h₁, h₂, h₃⟩ := H κ T
  refine ⟨m, fun i => ω (x i), fun i => ω (x' i), μ, μ', fun U g j ok => (congrArg ω (h₁ U g j ok)).trans ?_, fun U g j ok => (congrArg ω (h₂ U g j ok)).trans ?_,
    fun U g j ok => (congrArg ω (h₃ U g j ok)).trans ?_⟩ <;> simp only [map_sum, ω.map_mul, RingHom.comp_apply]

variable (S r κ X) in
def pairs [Module B X] (f : 𝔸 B T.LevelClassGroup) (t : B) : AddSubmonoid ((𝔷.zetaAlphabet r S).L → X × X) where
  carrier := {z | ∃ (ι : Type) (_ : Fintype ι) (μ : ι → 𝔸 B T.LevelClassGroup) (x : ι → X), ∀ U g j ok,
    (z ⟨(κ, ⟨T, U, g, j⟩), ok⟩).1 = comb μ x U g j ∧ t • (z ⟨(κ, ⟨T, U, g, j⟩), ok⟩).2 = comb (fun i => f * μ i) x U g j}
  zero_mem' := ⟨Empty, inferInstance, 0, 0, by simp [comb]⟩
  add_mem' := fun ⟨_, _, μ, x, h⟩ ⟨_, _, ν, y, k⟩ => ⟨_, inferInstance, Sum.elim μ ν, Sum.elim x y, fun U g j ok => by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add, h U g j ok, k U g j ok, comb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, and_self]⟩

theorem mem_pairs [Module B X] (dp : S.IsDeep) {g : C.𝕋₃ (OO W) D.K →+* B} [IsLocalHom g] {χ : B →+* k} {a a' c : (𝔷.zetaAlphabet r S).L → k} (h : Times u (χ.comp g) a a' c)
    {θ : 𝔸 B T.LevelClassGroup} {t : B} (ne : χ t ≠ 0) (eq : ∀ U g j ok, χ t * a' ⟨(κ, ⟨T, U, g, j⟩), ok⟩ = χ (co θ U g j)) (E : k →+ X) (hE : ∀ b y, E (χ b * y) = b • E y) :
    (fun l => (E (a l), E (c l))) ∈ pairs S r κ X (unit T u κ g * θ) t := by
  obtain ⟨A, _, _, π, _, ψ, su, inj, rfl⟩ := exists_image χ
  have H := timesAt (g := π.comp g) inj h κ T
  obtain ⟨m, x, _, μ, _, h₁, -⟩ := id H
  obtain ⟨ν, rfl⟩ := (show Surjective (measureRingMap π : 𝔸 B T.LevelClassGroup → _) from ArtinSoluble.Iwasawa.mapCoeff_surjective (p := p) (map_surjective_of_isLocalHom su)).comp_left μ
  have h₃ := H.isMeas (x' := fun _ : Unit => (ψ.comp π t)⁻¹) (μ' := fun _ => measureRingMap π θ) dp h₁ fun U g j ok => by
    rw [Fintype.sum_unique, coeff_measureMap, eq_inv_mul_iff_mul_eq₀ ne]; exact eq U g j ok
  refine ⟨_, inferInstance, ν, fun i => E (x i), fun U y j ok => ?_⟩
  simp only [comb, ← hE, ← map_sum]
  rw [h₁ U y j ok, h₃ U y j ok, Fintype.sum_prod_type, Finset.mul_sum]
  constructor <;> refine congrArg E (Finset.sum_congr rfl fun i _ => ?_)
  · simp only [comp_apply, coeff_measureMap]; exact mul_comm _ _
  rw [Fintype.sum_unique]
  simp only [comp_apply]
  rw [← measureMap_unit, ← (measureRingMap π).map_mul, ← (measureRingMap π).map_mul, coeff_measureMap, mul_right_comm _ θ]
  simp only [RingHom.comp_apply] at ne ⊢
  field_simp

variable (𝔷 S) in
def Frac (J : Ideal (𝕋 (OO W) D.K n)) : Prop := ∀ (B : Type) [CommRing B] [IsCNL B] (g : 𝕋 (OO W) D.K n →+* B) [IsLocalHom g], J ≤ RingHom.ker g →
  ∀ (κ : 𝔷.Kind) (T : D.K.Lev), 𝔷.X κ ⊔ S ≤ T → ∃ t ∉ J, ∃ θ : 𝔸 B T.LevelClassGroup, (∀ U a j, ∃ y, co θ U a j = g y ∧ (𝔱.fr n S).Th J (𝔷.op n S (κ, ⟨T, U, a, j⟩)) y t) ∧
    ∀ N ∈ [⊥, CommGroup.torsion T.LevelClassGroup], 𝔷.Reg S κ T N → ∀ 𝔭 : Ideal B, 𝔭.IsPrime → 𝔭.comap g ≤ J → NoDiv N 𝔭 θ

def IsVal (J : Ideal (𝕋 (OO W) D.K n)) (g : 𝕋 (OO W) D.K n →+* k) (a : (𝔷.zetaAlphabet r S).L → k) : Prop := ∀ l y t, (𝔱.fr n S).Th J (𝔷.op n S l.1) y t → g t * a l = g y

variable (dp : S.IsDeep) {J : Ideal (𝕋 (OO W) D.K C.k')} (fr : Frac S 𝔷 J) {g : C.𝕋₃ (OO W) D.K →+* R} {φ : R →+* k} (inj : Injective φ)
  (ker : ∀ t ∈ J, g (C.in₂ (OO W) D.K t) = 0) (un : ∀ t ∉ J, IsUnit (g (C.in₂ (OO W) D.K t))) {ρ₁ ρ : (𝔷.zetaAlphabet r S).L → V} {v : (𝔷.zetaAlphabet r S).L → k}
  {a a' c : (𝔷.zetaAlphabet r S).L → ResidueField R} (h : ZetaOperatorFamily.IsProd u (φ.comp g) ρ₁ v ρ) (h' : Times u ((residue R).comp g) a a' c)
  (hv : IsVal J ((φ.comp g).comp (C.in₂ (OO W) D.K).toRingHom) v) (ha : IsVal J (((residue R).comp g).comp (C.in₂ (OO W) D.K).toRingHom) a')
include dp fr inj ker un h h' hv ha

theorem mem_two [Module R X] (E : V →+ X) (F : ResidueField R →+ X) (hE : ∀ r y, E (φ r • y) = r • E y) (hF : ∀ r y, F (residue R r * y) = r • F y) (M : Submodule R X)
    (mem : ∀ l, E (ρ (inc 𝔷 r S l)) + F (c (inc 𝔷 r S l)) ∈ M) (l) : E (ρ₁ (inc 𝔷 r S l)) + F (a (inc 𝔷 r S l)) ∈ M := by
  obtain ⟨B, _, _, q, _, ψ, rfl, iψ⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (q : C.𝕋₃ (OO W) D.K →+* B) (_ : IsLocalHom q) (ψ : B →+* R),
      ψ.comp q = g ∧ RingHom.ker g ≤ RingHom.ker q := by
    obtain ⟨B, _, _, q, lo, χ, su, i, e, -⟩ := of_times (h 0)
    have k : RingHom.ker q = RingHom.ker g := by rw [← RingHom.ker_comp_of_injective q i, e, RingHom.ker_comp_of_injective g inj]
    exact ⟨B, inferInstance, inferInstance, q, lo, (factor su k.le).imp fun _ e => ⟨e, k.ge⟩⟩
  obtain ⟨⟨κ, T, U, y, j⟩, ok⟩ := l
  obtain ⟨N, hN, re, iff⟩ := exists_sub dp ok
  obtain ⟨t, nt, θ, th, nd⟩ := fr B (q.comp (C.in₂ (OO W) D.K).toRingHom) (fun t m => iψ (ker t m)) κ T ok.le
  let _ := ψ.toAlgebra
  let _ := Module.compHom X ψ
  have : IsScalarTower B R X := .of_algebraMap_smul fun _ _ => rfl
  have key {k : Type} [Field k] (φ : R →+* k) {a a' c : (𝔷.zetaAlphabet r S).L → k} (h : Times u (φ.comp (ψ.comp q)) a a' c)
      (hv : IsVal J ((φ.comp (ψ.comp q)).comp (C.in₂ (OO W) D.K).toRingHom) a') (E : k →+ X) (hE : ∀ r y, E (φ r * y) = r • E y) :=
    mem_pairs (κ := κ) (χ := φ.comp ψ) (g := q) (θ := θ) (t := q (C.in₂ (OO W) D.K t)) dp h ((un t nt).map φ).ne_zero
      (fun U g j ok => by obtain ⟨y, e, k⟩ := th U g j; rw [e]; exact hv ⟨_, ok⟩ y t k) E fun b => hE (ψ b)
  obtain ⟨ι, _, μ, x, e⟩ : (fun l => (E (ρ₁ l) + F (a l), E (ρ l) + F (c l))) ∈ pairs S r κ X (unit T u κ q * θ) (q (C.in₂ (OO W) D.K t)) := by
    have e := Module.finBasis k V
    have m := AddSubmonoid.add_mem _ (AddSubmonoid.sum_mem _ (t := .univ) fun i _ => key φ (h (e.coord i)) hv
      (.mk' (fun y => E (y • e i)) fun _ _ => by rw [add_smul, map_add]) fun r y => by simp only [AddMonoidHom.mk'_apply, mul_smul, hE]) (key _ h' ha F hF)
    refine Set.mem_of_eq_of_mem (funext fun l => ?_) m
    simp only [Pi.add_apply, Finset.sum_apply, ← prod_mk_sum, AddMonoidHom.mk'_apply, comp_apply, ← map_sum, e.coord_apply, e.sum_repr, Prod.mk_add_mk]
  obtain ⟨s, ns, m⟩ := cancel_at (p := p) μ x hN (f := unit T u κ q * θ) ((NoDiv.unit (p := p) _ (isUnit_unit q)).mul <| nd N hN (re rfl) ((maximalIdeal R).comap ψ) inferInstance fun t m => by_contra fun n => m (un t n))
  replace m := coefs_le (V := M.restrictScalars B) (fun U g j l => by
    rw [← (e U g j (inc 𝔷 r S ⟨_, (iff U g j).2 l⟩).2).2]; exact Submodule.smul_mem _ _ (mem ⟨_, (iff U g j).2 l⟩)) (m _ (mem_coefs ((iff U y j).1 ok) y j))
  rw [← (e U y j (inc 𝔷 r S ⟨_, ok⟩).2).1] at m
  exact (M.smul_mem_iff_of_isUnit (show IsUnit (ψ s) from not_not.1 ns)).1 m

theorem cancel_two : ∃ d, subst d φ (ρ ∘ inc 𝔷 r S) = ρ₁ ∘ inc 𝔷 r S ∧ subst d (residue R) (c ∘ inc 𝔷 r S) = a ∘ inc 𝔷 r S := by
  let _ := Module.compHom V φ
  have m := mem_two dp fr inj ker un h h' hv ha (.inl V (ResidueField R)) (.inr _ _) (fun r _ => Prod.ext rfl (smul_zero r).symm)
    (fun r y => Prod.ext (smul_zero r).symm (Algebra.smul_def r y).symm) (.span R (.range fun l => (ρ (inc 𝔷 r S l), c (inc 𝔷 r S l))))
  simp only [AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at m
  choose d e using fun l => Finsupp.mem_span_range_iff_exists_finsupp.1 (m (fun l => Submodule.subset_span ⟨l, rfl⟩) l)
  simp only [Finsupp.sum, Prod.smul_mk, ← prod_mk_sum, Prod.mk.injEq, Algebra.smul_def] at e
  exact ⟨d, funext fun l => (e l).1, funext fun l => (e l).2⟩

end CancellationLemmas₂
end ArtinAllFields.EF.RankInduction₂.Purity₃
