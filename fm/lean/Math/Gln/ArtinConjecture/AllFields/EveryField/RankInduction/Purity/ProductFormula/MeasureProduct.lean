import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ModuleMeasures
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
open ArtinSoluble.CA IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k k' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] [Field k'] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}
open MC ZetaOperatorFamily
open CancellationLemmas₂ (comb coefs)

section
variable {B G ι ι' κ κ' : Type} [CommRing B] [IsCNL B] [Algebra B k] [CommGroup G] [TopologicalSpace G] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
theorem comb_eq (μ : ι → 𝔸 B G) (x : ι → k) (U g j) : ∑ i, x i * algebraMap B k (co (μ i) U g j) = comb μ x U g j := by simp only [comb, Algebra.smul_def, mul_comm]

theorem co_one (U) : co (1 : 𝔸 B G) U 1 0 = 1 := by
  have : (1 : 𝕆 B).coeff 0 = 1 := by rw [← map_one (𝕆.of B), 𝕆.coeff_of]; simp
  simpa [co, MonoidAlgebra.one_def] using this

variable (p) [hG : ArtinSoluble.IsFiniteZpModule p G]
include hG
theorem own (μ : ι → 𝔸 B G) (x : ι → k) : ∃ s : Finset (OpenSubgroup G × G × ℤ), ∀ m (e : Fin m → OpenSubgroup G × G × ℤ), ↑s ⊆ Set.range e →
    ∃ ν : _ → 𝔸 B G, ∀ U g j, comb μ x U g j = comb ν (fun i => comb μ x (e i).1 (e i).2.1 (e i).2.2) U g j := by
  obtain ⟨t, sub, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (CancellationLemmas₂.coefs_fg (N := ⊥) μ x)
  choose! U g j _ h using sub
  refine ⟨t.image fun y => (@U y, @g y, @j y), fun m e le => (CancellationLemmas₂.lift (p := p) (N := ⊥) (by simp) (sp.le.trans (Submodule.span_mono fun y m => ?_))).imp fun _ h U => h U bot_le⟩
  exact (le (Finset.mem_image_of_mem _ m)).imp fun i e => by simp only [e, h m]

theorem comb_prod {μ : ι → 𝔸 B G} {μ' : ι' → 𝔸 B G} {ν : κ → 𝔸 B G} {ν' : κ' → 𝔸 B G} {x x' v v' U} (h : ∀ g j, comb (X := k) μ x U g j = comb ν v U g j)
    (h' : ∀ g j, comb (X := k) μ' x' U g j = comb ν' v' U g j) (f : 𝔸 B G) (g j) :
    comb (fun i : ι × ι' => f * μ i.1 * μ' i.2) (fun i => x i.1 * x' i.2) U g j = comb (fun i : κ × κ' => f * ν i.1 * ν' i.2) (fun i => v i.1 * v' i.2) U g j := by
  trans comb (fun i : ι × κ' => f * μ i.1 * ν' i.2) (fun i => x i.1 * v' i.2) U g j
  · simp only [comb, Fintype.sum_prod_type, ← mul_smul_comm, ← Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (CancellationLemmas₂.comb_mul (p := p) h' _ g j)
  · simp only [comb, Fintype.sum_prod_type_right, ← smul_mul_assoc, ← Finset.sum_mul, mul_right_comm f _ (ν' _)]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (CancellationLemmas₂.comb_mul (p := p) h _ g j)

theorem comb_reg (inj : Function.Injective (algebraMap B k)) {N} (hN : N ∈ [⊥, CommGroup.torsion G]) {μ' : ι' → 𝔸 B G} {x' : ι' → k} {t : _ → _ → _ → B}
    (e : ∀ U g j, comb μ' x' U g j = algebraMap B k (t U g j)) (reg : ∀ ν : 𝔸 B G, (∀ U g j, co ν U g j = t U g j) → CancellationLemmas₂.NoDiv N ⊥ ν) {f : 𝔸 B G} (un : IsUnit f)
    (μ : ι → 𝔸 B G) (x : ι → k) (z : ∀ U g j, N ≤ U.toSubgroup → comb (fun i : ι × ι' => f * μ i.1 * μ' i.2) (fun i => x i.1 * x' i.2) U g j = 0) (U g j) (le : N ≤ U.toSubgroup) :
    comb μ x U g j = 0 := by
  have := inj.isDomain
  obtain ⟨ν, h⟩ := CancellationLemmas₂.lift (p := p) (N := ⊥) (μ := μ') (x := x') (v := fun _ : Unit => 1) (by simp) (CancellationLemmas₂.coefs_le fun U g j _ => by
    rw [e, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩))
  replace h := fun U => h U bot_le
  obtain ⟨s, ne, c⟩ := CancellationLemmas₂.cancel_at (p := p) μ x hN ((CancellationLemmas₂.NoDiv.unit (p := p) ⊥ un).mul (reg (ν ()) fun U g j => inj (by rw [← e, h, ← comb_eq]; simp)))
  have := CancellationLemmas₂.coefs_le (V := ⊥) (fun U g j l => by
    simpa [comb, Fintype.sum_prod_type, mul_right_comm f (μ _)] using (comb_prod p (fun _ _ => rfl) (h U) f g j).symm.trans (z U g j l)) (c _ (CancellationLemmas₂.mem_coefs le g j))
  rw [Submodule.mem_bot, Algebra.smul_def] at this
  exact (mul_eq_zero.1 this).resolve_left ((map_ne_zero_iff _ inj).2 ne)
end

theorem exists_image {B : Type} [CommRing B] [IsCNL B] (ψ : B →+* k) : ∃ (B' : Type) (_ : CommRing B') (_ : IsCNL B') (q : B →+* B') (_ : IsLocalHom q) (φ : B' →+* k),
    Function.Surjective q ∧ Function.Injective φ ∧ ∀ b, φ (q b) = ψ b :=
  have := RingHom.ker_isPrime ψ
  have : IsCNL (B ⧸ RingHom.ker ψ) := isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective
  ⟨_, _, this, _, .of_surjective _ Ideal.Quotient.mk_surjective, _, Ideal.Quotient.mk_surjective, ψ.kerLift_injective, fun _ => rfl⟩

section
variable {R B B' : Type} [CommRing R] [IsCNL R] [CommRing B] [IsCNL B] [CommRing B'] [IsCNL B'] (f : R →+* B) [IsLocalHom f] (w : 𝔸 R S.H) (μ ν : 𝔸 B T.LevelClassGroup)
theorem co_push (q : B →+* B') [IsLocalHom q] (U g j) : co (glob S T (measureRingMap (q.comp f) w) * measureRingMap q μ * measureRingMap q ν) U g j = q (co (glob S T (measureRingMap f w) * μ * ν) U g j) := by
  rw [← CancellationLemmas₂.coeff_measureMap, RingHom.map_mul, RingHom.map_mul, ← CancellationLemmas₂.measureMap_comp, show ∀ b, glob S T (measureRingMap q b) = measureRingMap q (glob S T b) from fun _ => ArtinSoluble.Iwasawa.push_mapCoeff ..]

theorem co_scale {w'} {z : R} (e : w' = algebraMap R _ z * w) (U g j) : co (glob S T (measureRingMap f w') * μ * ν) U g j = f z * co (glob S T (measureRingMap f w) * μ * ν) U g j := by
  have : glob S T (measureRingMap f (algebraMap R _ z)) = algebraMap B _ (f z) := by
    rw [IsScalarTower.algebraMap_apply R (𝕆 R), measureRingMap, ArtinSoluble.Iwasawa.mapCoeff_algebraMap, BoundaryRing₂.mapAlg]; exact AlgHom.commutes ..
  rw [e, RingHom.map_mul, RingHom.map_mul, this, ← CancellationLemmas₂.co_smul]; simp only [mul_assoc]
end

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u u' : 𝔷.Units n S} {r : Bool} {g : C.𝕋₃ (OO W) D.K →+* k} {a a' c : (𝔷.zetaAlphabet false S).L → k} {κ : 𝔷.Kind}

def incl (l : (𝔷.zetaAlphabet r S).L) : (𝔷.zetaAlphabet false S).L := ⟨l.1, l.2.le, nofun, l.2.letter⟩
def cosetLetter (dp : S.IsDeep) (le : 𝔷.X κ ⊔ S ≤ T) (U : OpenSubgroup T.LevelClassGroup) (g : T.LevelClassGroup) (j : ℤ) : (𝔷.zetaAlphabet false S).L := ⟨(κ, ⟨T, U, g, j⟩), le, nofun, fun _ => ZetaOperatorFamily.isLetter dp le⟩

theorem times_spec (dp : S.IsDeep) (h : Times u g a a' c) (𝒢 : Subring (k × k')) (z : ∀ y, (0, y) ∈ 𝒢 → y = 0) {g' : _ →+* k'} (hg : ∀ x, (g x, g' x) ∈ 𝒢)
    {b b' d : (𝔷.zetaAlphabet false S).L → k'} (hb : ∀ l, (a l, b l) ∈ 𝒢) (hb' : ∀ l, (a' l, b' l) ∈ 𝒢) (hd : ∀ l, (c l, d l) ∈ 𝒢) (r) :
    Times (r := r) u g' (b ∘ incl) (b' ∘ incl) (d ∘ incl) := by
  obtain ⟨B, _, _, g₀, φ, f, lf, su, -, rfl, ef, h⟩ := h
  obtain ⟨ψ, rfl⟩ : ∃ ψ : B →+* k', ψ.comp g₀ = g' := ⟨_, g₀.liftOfRightInverse_comp _ (Function.rightInverse_surjInv su) ⟨g', fun x (m : _ = _) => z _ (by simpa [m] using hg x)⟩⟩
  obtain ⟨B', _, _, q, _, φ', sq, inj, e⟩ := exists_image ψ
  let := φ.toAlgebra
  refine ⟨B', _, ‹_›, q.comp g₀, φ', q.comp f, inferInstance, sq.comp su, inj, RingHom.ext fun _ => e _, fun z => congrArg q (ef z), fun κ T => ?_⟩
  by_cases le : 𝔷.X κ ⊔ S ≤ T; swap
  · refine ⟨0, 0, 0, 0, 0, ?_, ?_, ?_⟩ <;> exact fun _ _ _ h => (le h.le).elim
  obtain ⟨m, x, x', μ, μ', h, h', H⟩ := h κ T
  replace h (U g j) : a (cosetLetter dp le U g j) = _ := (h U g j _).trans (comb_eq μ x U g j)
  replace h' (U g j) : a' (cosetLetter dp le U g j) = _ := (h' U g j _).trans (comb_eq μ' x' U g j)
  obtain ⟨s, o⟩ := own p μ x
  obtain ⟨s', o'⟩ := own p μ' x'
  obtain ⟨M, t, -, ht⟩ := (s.finite_toSet.union s'.finite_toSet).fin_param
  obtain ⟨ν, o⟩ := o M t (by simp [ht])
  obtain ⟨ν', o'⟩ := o' M t (by simp [ht])
  let l i := cosetLetter dp le (t i).1 (t i).2.1 (t i).2.2
  have key {ι : Type} [Fintype ι] {ν : ι → 𝔸 B T.LevelClassGroup} {x : ι → k} {y : ι → k'} {α β U g j} (m : (α, β) ∈ 𝒢) (e : α = comb ν x U g j) (xy : ∀ i, (x i, y i) ∈ 𝒢) :
      β = ∑ i, y i * ψ (co (ν i) U g j) := by
    have := sub_mem m (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (xy i) ((su.forall (p := fun b => (φ b, ψ b) ∈ 𝒢)).2 hg (co (ν i) U g j)))
    simp only [Prod.mk_mul_mk, ← prod_mk_sum, Prod.mk_sub_mk, e, ← comb_eq, show algebraMap B k = φ from rfl, sub_self] at this
    exact sub_eq_zero.1 (z _ this)
  have m (U g j) := h U g j ▸ hb (cosetLetter dp le U g j)
  have m' (U g j) := h' U g j ▸ hb' (cosetLetter dp le U g j)
  refine ⟨M, b ∘ l, b' ∘ l, fun i => measureRingMap q (ν i), fun i => measureRingMap q (ν' i), fun U g j _ => ?_, fun U g j _ => ?_, fun U g j _ => ?_⟩ <;> simp only [co_push, CancellationLemmas₂.coeff_measureMap, e]
  · exact key (m U g j) (o U g j) fun _ => m ..
  · exact key (m' U g j) (o' U g j) fun _ => m' ..
  · exact key (hd (cosetLetter dp le U g j)) (((H U g j _).trans (comb_eq ..)).trans (comb_prod p (o U) (o' U) _ g j)) fun _ => 𝒢.mul_mem (m ..) (m' ..)

theorem times_scale (h : Times u g a a' c) {z : _ → OO (𝔱.fr n S).Λ} (e : ∀ κ, (u' κ).1 = algebraMap _ _ (z κ) * (u κ).1) :
    Times u' g a a' fun l => g (C.in₀ _ _ ((𝔱.fr n S).ι (z l.1.1))) * c l := by
  obtain ⟨B, _, _, g₀, φ, f, lf, su, inj, rfl, ef, h⟩ := h
  refine ⟨B, _, ‹_›, g₀, φ, f, lf, su, inj, rfl, ef, fun κ T => ?_⟩
  obtain ⟨m, x, x', μ, μ', h, h', H⟩ := h κ T
  refine ⟨m, x, x', μ, μ', h, h', fun U g j ok => ?_⟩
  simp only [H U g j ok, co_scale f _ _ _ (e κ), φ.map_mul, ef, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

def IsOne {m : ℕ} (g : 𝕋 (OO W) D.K m →+* k) (a : (𝔷.zetaAlphabet false S).L → k) : Prop := m = 0 ∧ hecke (Cond.all (OO W) m {} S) ≤ RingHom.ker g ∧
  ∀ val, (𝔱.fr m S).Has ((𝔱.fr m S).ord 𝔱.𝔫) g val → ∀ l, a l = val (𝔷.op m S l.1)

def IsNonvanishingOnModuli (a : (𝔷.zetaAlphabet false S).L → k) : Prop := ∀ (dp : S.IsDeep) κ T (le : 𝔷.X κ ⊔ S ≤ T), ∀ N ∈ [⊥, CommGroup.torsion T.LevelClassGroup], 𝔷.Reg S κ T N →
  ¬ ∀ U g j, N ≤ U.toSubgroup → a (cosetLetter dp le U g j) = 0

theorem live_of_times [CharZero k] (hS : S.Large) (h : Times u g a a' c) (ha : IsOne (g.comp (C.in₁ _ _).toRingHom) a ∨ IsNonvanishingOnModuli a) (ha' : IsOne (g.comp (C.in₂ _ _).toRingHom) a') : IsNonvanishingOnModuli c := by
  intro dp κ T le N hN reg z
  obtain ⟨B, _, _, g₀, φ, f, lf, su, inj, rfl, -, h⟩ := h
  let := φ.toAlgebra
  have := inj.isDomain
  have := φ.charZero
  have l₀ := IsLocalHom.of_surjective g₀ su
  have one {m} {i : 𝕋 (OO W) D.K m →ₐ[OO W] C.𝕋₃ (OO W) D.K} {a : (𝔷.zetaAlphabet false S).L → k} (h : IsOne ((φ.comp g₀).comp i.toRingHom) a) :
      ∃ t : _ → _ → _ → B, (∀ U g j, a (cosetLetter dp le U g j) = algebraMap B k (t U g j)) ∧ ∀ ν : 𝔸 B T.LevelClassGroup, (∀ U g j, co ν U g j = t U g j) → CancellationLemmas₂.NoDiv N ⊥ ν := by
    obtain ⟨rfl, ke, h⟩ := h
    rw [RingHom.comp_assoc] at ke h
    rw [RingHom.ker_comp_of_injective _ inj] at ke
    obtain ⟨val, has, -⟩ := has_one 𝔱 dp hS ke
    exact ⟨fun U g j => val (𝔷.op 0 S (κ, ⟨T, U, g, j⟩)), fun U g j => h _ (has.map φ) _, fun μ e ν => reg B _ val μ ν ⟨fun x u => .of_map i x (l₀.1 _ u)⟩ ke has e⟩
  obtain ⟨m, x, x', μ, μ', h, h', H⟩ := h κ T
  replace h (U g j) : a (cosetLetter dp le U g j) = _ := (h U g j _).trans (comb_eq μ x U g j)
  replace h' (U g j) : a' (cosetLetter dp le U g j) = _ := (h' U g j _).trans (comb_eq μ' x' U g j)
  obtain ⟨t, e, r⟩ := one ha'
  simp only [h'] at e
  have z := comb_reg p inj hN e r (((u κ).isUnit.map (measureRingMap f)).map (glob _ T)) μ x fun U g j l => ((H U g j _).trans (comb_eq ..)).symm.trans (z U g j l)
  rcases ha with ha | ha; swap
  · exact ha dp κ T le N hN reg (by simpa only [h])
  obtain ⟨t, e, r⟩ := one ha
  simp only [h] at e
  simpa [comb, co_one] using comb_reg p inj hN e r isUnit_one (fun _ : Unit => 1) (fun _ => 1) (by simpa [comb, Fintype.sum_prod_type] using z) ⊤ 1 0 le_top

end ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
