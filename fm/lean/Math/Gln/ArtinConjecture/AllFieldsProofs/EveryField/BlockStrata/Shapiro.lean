import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.DefsKey
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions.Combinatorics
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.Norm
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical Pointwise
open Matrix NumberField Function Topology
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh
open ArtinAllFields.Cx.Lc

namespace StratumShapiroLemma

section general
variable {p N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {U : Subgroup (GA K N)} {π : Submodule R (GA K N → W)} {A₁ A : Set (Pos K)} {k : ℕ}

omit [NumberField K] in
theorem finrank_standard_step (le : k ≤ N) : Module.finrank K (EndAndLeviPositions.stp N K k) = k := by
  have e : EndAndLeviPositions.jumps (⊤ : CoordSubspace K N) = Finset.range N :=
    Finset.eq_of_subset_of_card_le (EndAndLeviPositions.jumps_subset _) (by rw [EndAndLeviPositions.card_jumps]; simp)
  have := EndAndLeviPositions.lo_jumps (⊤ : CoordSubspace K N) k
  rw [top_inf_eq, e] at this
  rw [← this, EndAndLeviPositions.lo, Finset.inter_eq_right.2 (Finset.range_mono le), Finset.card_range]

theorem exists_move (le : k ≤ N) (F : CoordSubspace K N) (hF : Module.finrank K F = k) : ∃ γ : GeneralLinearOver K N, CoordSubspace.move γ F = EndAndLeviPositions.stp N K k := by
  obtain ⟨F', c⟩ := F.exists_isCompl
  obtain ⟨E', c'⟩ := (EndAndLeviPositions.stp N K k).exists_isCompl
  have a := Submodule.finrank_add_eq_of_isCompl c
  have a' := Submodule.finrank_add_eq_of_isCompl c'
  have fk := finrank_standard_step (K := K) le
  let e₁ := LinearEquiv.ofFinrankEq (R := K) F (EndAndLeviPositions.stp N K k) (by omega)
  let e₂ := LinearEquiv.ofFinrankEq (R := K) F' E' (by omega)
  let e : (Fin N → K) ≃ₗ[K] (Fin N → K) :=
    (Submodule.prodEquivOfIsCompl _ _ c).symm.trans ((e₁.prodCongr e₂).trans (Submodule.prodEquivOfIsCompl _ _ c'))
  let γ : GeneralLinearOver K N := ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩
  have g : γ.val.mulVecLin = e.toLinearMap := LinearMap.ext fun x => by simp [γ, LinearMap.toMatrix'_mulVec]
  have he : ∀ y : F, e y = e₁ y := fun y => by simp [e]
  refine ⟨γ, ?_⟩
  rw [CoordSubspace.move_coe, g]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (show e y = e₁ ⟨y, hy⟩ from he ⟨y, hy⟩) ▸ (e₁ ⟨y, hy⟩).2
  · exact fun hx => ⟨e₁.symm ⟨x, hx⟩, Subtype.coe_prop _, (he _).trans (by simp)⟩

omit [NumberField K] in
theorem shares_map (γ : GeneralLinearOver K N) (s : List (SubspaceFlagVertex K N)) (F : CoordSubspace K N) : Shares (s.map (γ • ·)) (CoordSubspace.move γ F) ↔ Shares s F := by
  have inj : Injective (CoordSubspace.move γ) :=
    Submodule.map_injective_of_injective (f := γ.val.mulVecLin) (mulVec_injective_of_isUnit γ.isUnit)
  constructor
  · intro h v m
    obtain ⟨G, hG, e⟩ : CoordSubspace.move γ F ∈ CoordSubspace.move γ '' v.fl := h _ (List.mem_map.2 ⟨v, m, rfl⟩)
    exact inj e ▸ hG
  · exact fun h => List.forall_mem_map.2 fun v m => ⟨F, h v m, rfl⟩

omit [NumberField K] in
theorem move_inv (γ : GeneralLinearOver K N) (F : CoordSubspace K N) : CoordSubspace.move γ (CoordSubspace.move γ⁻¹ F) = F := by
  simp [← Submodule.map_comp, ← mulVecLin_mul]

theorem shares_unique {s : List (SubspaceFlagVertex K N)} (ne : s ≠ []) {F G : CoordSubspace K N} (hF : Shares s F) (hG : Shares s G)
    (e : Module.finrank K F = Module.finrank K G) : F = G := by
  obtain ⟨v, m⟩ := List.exists_mem_of_ne_nil s ne
  rcases v.chain.total (hF v m) (hG v m) with l | l
  · exact Submodule.eq_of_le_of_finrank_eq l e
  · exact (Submodule.eq_of_le_of_finrank_eq l e.symm).symm

omit [NumberField K] in
theorem finrank_move (γ : GeneralLinearOver K N) (F : CoordSubspace K N) : Module.finrank K (CoordSubspace.move γ F) = Module.finrank K F :=
  (F.equivMapOfInjective _ (mulVec_injective_of_isUnit γ.isUnit)).finrank_eq.symm

omit [NumberField K] in
theorem shares_par (γ : par (EndAndLeviPositions.stp N K k)) (s : List (SubspaceFlagVertex K N)) :
    Shares (s.map (γ.1 • ·)) (EndAndLeviPositions.stp N K k) ↔ Shares s (EndAndLeviPositions.stp N K k) := by
  simpa only [show CoordSubspace.move γ.1 (EndAndLeviPositions.stp N K k) = EndAndLeviPositions.stp N K k from γ.2] using shares_map γ.1 s (EndAndLeviPositions.stp N K k)

theorem allows_move (B : Set (Pos K)) (γ : GeneralLinearOver K N) (F : CoordSubspace K N) (a : GA K N) :
    X.Allows B (CoordSubspace.move γ F) (X.emb γ * a) ↔ X.Allows B F a := by
  rw [Side.Allows, Side.Allows, X.pos_move]
  exact or_congr (Submodule.map_eq_bot_iff (e := (GeneralLinearGroup.toLin γ).toLinearEquiv))
    (or_congr (Submodule.map_eq_top_iff (e := (GeneralLinearGroup.toLin γ).toLinearEquiv)) .rfl)

omit [Fact p.Prime] in
theorem alive_subset_of_subset (le : A₁ ⊆ A) (s : List (SubspaceFlagVertex K N)) : X.alive A₁ s ⊆ X.alive A s :=
  fun _ h G sh => (h G sh).imp_right (Or.imp_right (le ·))

variable (X S U π A₁ A k) in
structure Hyp : Prop where
  le : A₁ ⊆ A
  kN : k ≤ N
  back : ∀ (G : CoordSubspace K N) (a : GA K N), X.Allows A G a → ¬ X.Allows A₁ G a → Module.finrank K G = k
  dec : ∀ {s : List (SubspaceFlagVertex K N)}, s ≠ [] → Shares s (EndAndLeviPositions.stp N K k) → ∀ {f}, f ∈ coef S U π ⊓ vanish R W (X.alive A₁ s) →
    ∃ c ∈ coef S U π ⊓ vanish R W {x | X.Allows A₁ (EndAndLeviPositions.stp N K k) x}, f - c ∈ vanish R W (X.alive A s)

omit [Fact p.Prime] in
theorem alive_set_eq (le : A₁ ⊆ A) (kN : k ≤ N) (back : ∀ (G : CoordSubspace K N) (a : GA K N), X.Allows A G a → ¬ X.Allows A₁ G a → Module.finrank K G = k)
    {s : List (SubspaceFlagVertex K N)} (hs : s ≠ []) (sh : Shares s (EndAndLeviPositions.stp N K k)) :
    X.alive A₁ s = X.alive A s ∩ {a | X.Allows A₁ (EndAndLeviPositions.stp N K k) a} := by
  refine Set.Subset.antisymm (fun a m => ⟨alive_subset_of_subset le s m, m _ sh⟩) fun a ⟨m, q⟩ G g => ?_
  by_contra na
  exact na (shares_unique hs g sh ((back _ _ (m G g) na).trans (finrank_standard_step kN).symm) ▸ q)

omit [Fact p.Prime] in
theorem alive_eq_of_finrank_ne (h : Hyp X S U π A₁ A k) {s : List (SubspaceFlagVertex K N)}
    (none : ∀ F, Shares s F → Module.finrank K F ≠ k) : X.alive A₁ s = X.alive A s := by
  refine Set.Subset.antisymm (alive_subset_of_subset h.le s) fun a m G g => ?_
  by_contra na
  exact none G g (h.back _ _ (m G g) na)

variable (X S U π A₁ A) in
abbrev big : Sys R (GeneralLinearOver K N) (SubspaceFlagVertex K N) (GA K N → W) := X.rel (coef S U π) A₁ A

variable (X S U π A₁ A k) in
abbrev flat : Sys R (ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)) (SubspaceFlagVertex K N) (GA K N → W) := flatB X (coef S U π) A₁ A k

omit [Fact p.Prime] in
theorem sub_pos {s : List (SubspaceFlagVertex K N)} (sh : Shares s (EndAndLeviPositions.stp N K k)) :
    (flat X S U π A₁ A k).sub s = coef S U π ⊓ vanish R W {a | X.Allows A₁ (EndAndLeviPositions.stp N K k) a} := if_pos sh

omit [Fact p.Prime] in
theorem null_pos {s : List (SubspaceFlagVertex K N)} (sh : Shares s (EndAndLeviPositions.stp N K k)) :
    (flat X S U π A₁ A k).null s = vanish R W (X.alive A s) := if_pos sh

omit [Fact p.Prime] in
theorem sub_neg {s : List (SubspaceFlagVertex K N)} (sh : ¬ Shares s (EndAndLeviPositions.stp N K k)) : (flat X S U π A₁ A k).sub s = ⊥ := if_neg sh

omit [Fact p.Prime] in
theorem null_neg {s : List (SubspaceFlagVertex K N)} (sh : ¬ Shares s (EndAndLeviPositions.stp N K k)) : (flat X S U π A₁ A k).null s = ⊥ := if_neg sh

omit [Fact p.Prime] in
theorem sub_le (s : List (SubspaceFlagVertex K N)) : (flat X S U π A₁ A k).sub s ≤ (big X S U π A₁ A).sub s := by
  by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
  · rw [sub_pos sh]
    exact inf_le_inf_left _ fun f hf a m => hf a (m _ sh)
  · rw [sub_neg sh]; exact bot_le

omit [Fact p.Prime] in
theorem null_le (s : List (SubspaceFlagVertex K N)) : (flat X S U π A₁ A k).null s ≤ (big X S U π A₁ A).null s := by
  by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
  · exact (null_pos sh).le
  · rw [null_neg sh]; exact bot_le

theorem valid_flat : (flat X S U π A₁ A k).Valid := by
  have v : (big X S U π A₁ A).Valid := BorelIwasawa.valid_rel X
  have w := v.res (ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype Subtype.val_injective
  refine { w with
    sub_anti := fun t s n le => ?_, null_anti := fun t s n le => ?_, sub_act := fun γ s f m => ?_, null_act := fun γ s f m => ?_ }
  · by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · rw [sub_pos sh, sub_pos fun v m => sh v (le m)]
    · rw [sub_neg sh]; exact bot_le
  · by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · rw [null_pos sh, null_pos fun v m => sh v (le m)]; exact v.null_anti n le
    · rw [null_neg sh]; exact bot_le
  · change (fun a => f ((X.emb γ.1)⁻¹ * a)) ∈ (flat X S U π A₁ A k).sub (s.map (γ.1 • ·))
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · rw [sub_pos sh] at m
      rw [sub_pos ((shares_par γ s).2 sh)]
      refine ⟨BorelIwasawa.coef_left m.1 _, fun a ha => m.2 _ ?_⟩
      refine (allows_move A₁ γ.1 (EndAndLeviPositions.stp N K k) _).1 ?_
      rw [show CoordSubspace.move γ.1 (EndAndLeviPositions.stp N K k) = EndAndLeviPositions.stp N K k from γ.2, mul_inv_cancel_left]
      exact ha
    · rw [sub_neg sh, Submodule.mem_bot] at m
      subst m
      exact zero_mem _
  · change (fun a => f ((X.emb γ.1)⁻¹ * a)) ∈ (flat X S U π A₁ A k).null (s.map (γ.1 • ·))
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · rw [null_pos sh] at m
      rw [null_pos ((shares_par γ s).2 sh)]
      exact v.null_act γ.1 s f m
    · rw [null_neg sh, Submodule.mem_bot] at m
      subst m
      exact zero_mem _

omit [Fact p.Prime] in
theorem isMap_flat : (flat X S U π A₁ A k).IsMap (big X S U π A₁ A) Subtype.val id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    fun s _ a m => by simpa using sub_le s m, fun s _ a _ n => by simpa using null_le s n⟩

variable (X S U π A₁ A k) in
def Put (s : List (SubspaceFlagVertex K N)) (a : GA K N → W) (x : GeneralLinearOver K N × (GA K N → W)) : Prop :=
  Shares (s.map (x.1 • ·)) (EndAndLeviPositions.stp N K k) ∧ x.2 ∈ (flat X S U π A₁ A k).sub (s.map (x.1 • ·)) ∧
    (big X S U π A₁ A).ρ x.1 a - x.2 ∈ vanish R W (X.alive A (s.map (x.1 • ·)))

variable (X S U π A₁ A k) in
def back (s : List (SubspaceFlagVertex K N)) (a : GA K N → W) : (flat X S U π A₁ A k).Ch :=
  if e : ∃ x, Put X S U π A₁ A k s a x then (flat X S U π A₁ A k).of (s.map (e.choose.1 • ·)) e.choose.2 else 0

theorem lin_sub {T : Submodule R (GA K N → W)} {M : Type} [AddCommGroup M] [Module R M] {η : (GA K N → W) → M} (l : LinOn T η)
    {a b : GA K N → W} (ha : a ∈ T) (hb : b ∈ T) : η (a - b) = η a - η b := by
  have := l.comb (-1) hb ha
  rw [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at this
  exact this

omit [Fact p.Prime] in
theorem ρ_sub' (γ : GeneralLinearOver K N) (f g : GA K N → W) :
    (big X S U π A₁ A).ρ γ (f - g) = (big X S U π A₁ A).ρ γ f - (big X S U π A₁ A).ρ γ g := rfl

theorem back_eq {s : List (SubspaceFlagVertex K N)} {a : GA K N → W} {x : GeneralLinearOver K N × (GA K N → W)}
    (hx : Put X S U π A₁ A k s a x) : back X S U π A₁ A k s a = (flat X S U π A₁ A k).of (s.map (x.1 • ·)) x.2 := by
  have ex : ∃ x, Put X S U π A₁ A k s a x := ⟨x, hx⟩
  rw [back, dif_pos ex]
  obtain ⟨γ', c'⟩ := x
  generalize ex.choose_spec = hy
  revert hy
  generalize ex.choose = y
  obtain ⟨γ, c⟩ := y
  rintro ⟨sh, hc, hn⟩
  obtain ⟨sh', hc', hn'⟩ := hx
  dsimp only at *
  by_cases hs : s = []
  · simp [hs]
  have mem : γ' * γ⁻¹ ∈ ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k) := by
    have u : Shares s (CoordSubspace.move γ⁻¹ (EndAndLeviPositions.stp N K k)) := (shares_map γ s _).1 (by rwa [move_inv])
    have u' : Shares s (CoordSubspace.move γ'⁻¹ (EndAndLeviPositions.stp N K k)) := (shares_map γ' s _).1 (by rwa [move_inv])
    have e := shares_unique hs u' u (by rw [finrank_move, finrank_move])
    have : CoordSubspace.move γ' (CoordSubspace.move γ⁻¹ (EndAndLeviPositions.stp N K k)) = EndAndLeviPositions.stp N K k := by rw [← e, move_inv]
    simpa [ArtinAllFields.Ch.par, mulVecLin_mul, Submodule.map_comp] using this
  have v : (big X S U π A₁ A).Valid := BorelIwasawa.valid_rel X
  have hV : (flat X S U π A₁ A k).Valid := valid_flat
  let g : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k) := ⟨_, mem⟩
  have eqs : (s.map (γ • ·)).map ((flat X S U π A₁ A k).act g) = s.map (γ' • ·) := by
    show (s.map (γ • ·)).map ((γ' * γ⁻¹) • ·) = _
    simp [smul_smul]
  have m := eqs ▸ hV.sub_act g _ _ hc
  rw [← hV.of_act g hc, eqs]
  refine (sub_eq_zero.1 ?_).symm
  rw [← lin_sub ((flat X S U π A₁ A k).isCo_of.lin _) hc' m]
  refine Sys.of_null ?_
  rw [null_pos sh']
  have n₁ := v.null_act (γ' * γ⁻¹) _ _ hn
  rw [show (s.map (γ • ·)).map ((big X S U π A₁ A).act (γ' * γ⁻¹)) = s.map (γ' • ·) from eqs, ρ_sub',
    ← v.ρ_mul, inv_mul_cancel_right] at n₁
  have d := sub_mem n₁ hn'
  rw [sub_sub_sub_cancel_left] at d
  exact d

omit [Fact p.Prime] in
theorem back_none {s : List (SubspaceFlagVertex K N)} {a : GA K N → W} (no : ¬ ∃ x, Put X S U π A₁ A k s a x) : back X S U π A₁ A k s a = 0 := dif_neg no

theorem exists_put_of_shares (h : Hyp X S U π A₁ A k) {s : List (SubspaceFlagVertex K N)} (hs : s ≠ [])
    {γ : GeneralLinearOver K N} (sh : Shares (s.map (γ • ·)) (EndAndLeviPositions.stp N K k)) {a : GA K N → W} (ha : a ∈ (big X S U π A₁ A).sub s) :
    ∃ c, Put X S U π A₁ A k s a (γ, c) := by
  have v : (big X S U π A₁ A).Valid := BorelIwasawa.valid_rel X
  obtain ⟨c, hc, hn⟩ := h.dec (by simpa using hs) sh (v.sub_act γ s a ha)
  exact ⟨c, sh, by rwa [sub_pos sh], hn⟩

theorem isCo_back (h : Hyp X S U π A₁ A k) : (big X S U π A₁ A).IsCo (back X S U π A₁ A k) := by
  have v : (big X S U π A₁ A).Valid := BorelIwasawa.valid_rel X
  have nil (f : GA K N → W) : back X S U π A₁ A k [] f = 0 := by
    by_cases e : ∃ x, Put X S U π A₁ A k [] f x
    · obtain ⟨x, hx⟩ := e; simp [back_eq hx]
    · exact back_none e
  refine ⟨nil, fun s => .of_comb fun r a ha b hb => ?_, fun s a ha hn => ?_, fun γ s a ha _ => ?_⟩
  · by_cases hs : s = []
    · subst hs
      simp [nil]
    by_cases e : ∃ γ : GeneralLinearOver K N, Shares (s.map (γ • ·)) (EndAndLeviPositions.stp N K k)
    · obtain ⟨γ, sh⟩ := e
      obtain ⟨ca, hca⟩ := exists_put_of_shares h hs sh ha
      obtain ⟨cb, hcb⟩ := exists_put_of_shares h hs sh hb
      have hab : Put X S U π A₁ A k s (r • a + b) (γ, r • ca + cb) := by
        refine ⟨sh, add_mem (Submodule.smul_mem _ r hca.2.1) hcb.2.1, ?_⟩
        have := add_mem (Submodule.smul_mem _ r hca.2.2) hcb.2.2
        convert this using 1
        ext x
        simp [smul_sub]
        abel
      rw [back_eq hab, back_eq hca, back_eq hcb]
      exact ((flat X S U π A₁ A k).isCo_of.lin _).comb r hca.2.1 hcb.2.1
    · have z : ∀ f, back X S U π A₁ A k s f = 0 := fun f => back_none fun ⟨x, hx⟩ => e ⟨x.1, hx.1⟩
      simp [z]
  · by_cases e : ∃ x, Put X S U π A₁ A k s a x
    · obtain ⟨x, hx⟩ := e
      have : Put X S U π A₁ A k s a (x.1, 0) := ⟨hx.1, zero_mem _, by rw [sub_zero]; exact v.null_act x.1 s a hn⟩
      rw [back_eq this, Sys.of_zero]
    · exact back_none e
  · have key : ∀ x : GeneralLinearOver K N × (GA K N → W),
        Put X S U π A₁ A k (s.map ((big X S U π A₁ A).act γ)) ((big X S U π A₁ A).ρ γ a) x ↔ Put X S U π A₁ A k s a (x.1 * γ, x.2) := fun x => by
      have e : (s.map ((big X S U π A₁ A).act γ)).map (x.1 • ·) = s.map ((x.1 * γ) • ·) := v.list_mul x.1 γ s
      simp only [Put, e, ← v.ρ_mul]
    by_cases e : ∃ x, Put X S U π A₁ A k (s.map ((big X S U π A₁ A).act γ)) ((big X S U π A₁ A).ρ γ a) x
    · obtain ⟨x, hx⟩ := e
      rw [back_eq hx, back_eq ((key x).1 hx)]
      exact congrArg (fun l => (flat X S U π A₁ A k).of l x.2) (v.list_mul x.1 γ s)
    · rw [back_none e, back_none]
      exact fun ⟨x, hx⟩ => e ⟨(x.1 * γ⁻¹, x.2), (key _).2 (by simpa using hx)⟩

theorem bijective_map (h : Hyp X S U π A₁ A k) :
    Bijective ((flat X S U π A₁ A k).map (big X S U π A₁ A) id id) := by
  have v : (big X S U π A₁ A).Valid := BorelIwasawa.valid_rel X
  have co := isCo_back h
  let f := (flat X S U π A₁ A k).map (big X S U π A₁ A) id id
  let g := (big X S U π A₁ A).desc (back X S U π A₁ A k)
  have gf : g ∘ₗ f = LinearMap.id := Sys.hom_ext fun s hs a ha => by
    have m : a ∈ (big X S U π A₁ A).sub s := sub_le s ha
    simp only [f, g, LinearMap.comp_apply, isMap_flat.map_of ha, List.map_id, id, co.desc_of m, LinearMap.id_apply]
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · have : Put X S U π A₁ A k s a (1, a) := by
        simp [Put, sh, ha, v.ρ_one]
      simp [back_eq this]
    · rw [sub_neg sh, Submodule.mem_bot] at ha
      subst ha
      simpa [Sys.of_zero] using co.lin s |>.smul 0 0 (zero_mem _)
  have fg : f ∘ₗ g = LinearMap.id := Sys.hom_ext fun s hs a ha => by
    simp only [g, LinearMap.comp_apply, co.desc_of ha, LinearMap.id_apply]
    by_cases e : ∃ x, Put X S U π A₁ A k s a x
    · obtain ⟨⟨γ, c⟩, hx⟩ := e
      obtain ⟨-, hc, hn⟩ := id hx
      rw [back_eq hx]
      simp only [f, isMap_flat.map_of hc, List.map_id, id]
      have e₁ : (big X S U π A₁ A).of (s.map (γ • ·)) ((big X S U π A₁ A).ρ γ a) = (big X S U π A₁ A).of s a := v.of_act γ ha
      have m₁ : (big X S U π A₁ A).ρ γ a ∈ (big X S U π A₁ A).sub (s.map (γ • ·)) := v.sub_act γ s a ha
      have m₂ : c ∈ (big X S U π A₁ A).sub (s.map (γ • ·)) := sub_le _ hc
      rw [← e₁]
      refine (sub_eq_zero.1 ?_).symm
      rw [← lin_sub ((big X S U π A₁ A).isCo_of.lin _) m₁ m₂]
      exact Sys.of_null hn
    · rw [back_none e, map_zero]
      have none : ∀ F, Shares s F → Module.finrank K F ≠ k := fun F g r => by
        obtain ⟨γ, hγ⟩ := exists_move h.kN F r
        obtain ⟨c, hc⟩ := exists_put_of_shares h hs (hγ ▸ (shares_map γ s F).2 g) ha
        exact e ⟨_, hc⟩
      refine (Sys.of_null ?_).symm
      have := ha.2
      rwa [alive_eq_of_finrank_ne h none] at this
  exact ⟨HasLeftInverse.injective ⟨g, LinearMap.congr_fun gf⟩, RightInverse.surjective (LinearMap.congr_fun fg)⟩

end general

section block
variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  {X : Side p K} {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} {B : Blk N M K} {V : Rep.{0} R (GA K M)}

variable (p S B) in
def stab : Subgroup (GA K N) := (Par.blockParabolicSubgroup₃ B).comap (part S) ⊓ (cong p K N).comap (part Sᶜ)

theorem allows_stab (fin : B.V.Finite) {A : Set (Pos K)} (hA : X.IsSupp S A) (jA : B.Inv X A) {F : CoordSubspace K N} {a h : GA K N}
    (hh : h ∈ stab p S B) (ha : X.Allows A F a) : X.Allows A F (a * h) := by
  refine ha.imp_right (Or.imp_right fun m => ?_)
  obtain ⟨g, t, tri⟩ := Par.exists_tri X fin (b := part S h) hh.1
  refine hA _ (jA F a _ g t tri m) _ fun v hv => ?_
  have e : X.pos F (a * h) v = X.pos F (a * part S h) v := by
    conv_lhs => rw [← part_mul_compl S h, ← mul_assoc]
    refine X.pos_tri F _ fun i j l => ?_
    change (evG v (part Sᶜ h)).val i j = 0
    simp [hv, Matrix.one_apply_ne l.ne']
  exact ⟨by rw [e], fun i => by rw [e]⟩

theorem split (fin : B.V.Finite) {Z Z' : Set (GA K N)} (cl : IsClosed Z) (cl' : IsClosed Z')
    (st : ∀ a ∈ Z, ∀ h ∈ stab p S B, a * h ∈ Z) (st' : ∀ a ∈ Z', ∀ h ∈ stab p S B, a * h ∈ Z')
    {f : GA K N → V} (hf : f ∈ blockCoefficients X S δ B V) (z : ∀ a ∈ Z, a ∈ Z' → f a = 0) :
    ∃ g ∈ blockCoefficients X S δ B V, (∀ a ∈ Z, g a = 0) ∧ ∀ a ∈ Z', g a = f a := by
  obtain ⟨fl, un, sm, C, cC, z₀⟩ := hf
  have inv₁ (a : GA K N) (h : GA K N) (hh : h ∈ stab p S B) (f0 : f (a * h) = 0) : f a = 0 := by
    obtain ⟨g, t, tri⟩ := Par.exists_tri X fin (b := part S h) hh.1
    have u : f (a * part S h * part Sᶜ h) = f (a * part S h) := by
      simpa [part_part] using un _ hh.2 (a * part S h)
    rw [mul_assoc, part_mul_compl, f0] at u
    have := (fl a).1 (part S h, g, _) ((Par.mem_rel fin).2 ⟨t, by simpa [part_part] using tri, rfl⟩) 1
    simpa [part_part, ← u] using this.symm
  have inv (a : GA K N) (h : stab p S B) : f (a * h) = 0 ↔ f a = 0 :=
    ⟨inv₁ a h h.2, fun e => inv₁ _ _ (inv_mem h.2) (by simpa using e)⟩
  let F : GA K N → ℤ := fun a => if f a = 0 then 0 else 1
  have iF : Ind.IsInd (1 : stab p S B →* ℤˣ) F := by
    refine ⟨fun a h => by simp [F, inv a h], (Ind.lc_of_smooth sm).comp fun w => if w = 0 then (0 : ℤ) else 1,
      _, ((isCompact_cong (p := 1)).image (continuous_part S)).mul cC, fun a n => ?_⟩
    have fa : f a ≠ 0 := fun e => n (by simp [F, e])
    obtain ⟨b, m, k⟩ := BorelIwasawa.iwasawa a
    refine ⟨⟨part S b, Par.borel_le_parabolic (BorelIwasawa.part_mem_borel (BorelIwasawa.part_mem_borel m S) S), by simp [part_part]⟩, _, ⟨_, k, rfl⟩, _,
      not_imp_comm.1 (z₀ a) fa, ga_ext fun v => ?_⟩
    by_cases h : v ∈ S <;> simp [h]
  obtain ⟨G, iG, gZ, gZ'⟩ := iF.split BorelIwasawa.tower cl cl' (fun a m h => st a m h h.2) (fun a m h => st' a m h h.2)
    fun a m m' => by simp [F, z a m m']
  have Ginv (a : GA K N) {h : GA K N} (hh : h ∈ stab p S B) : G (a * h) = G a := by
    simpa using iG.eqv a ⟨h, hh⟩
  refine ⟨fun a => G a • f a, ⟨fun x => ?_, fun u m a => ?_, ?_, C, cC, fun a n => by simp [z₀ a n]⟩,
    fun a m => by simp [gZ a m], fun a m => ?_⟩
  · obtain ⟨e, c, C', k, e'⟩ := fl x
    refine ⟨fun b m a => ?_, ?_, C', k, fun a n => (congrArg (G (x * part S a) • ·) (e' a n)).trans (smul_zero _)⟩
    · obtain ⟨t, tri, -⟩ := (Par.mem_rel fin).1 m
      have hb : part S b.1 ∈ stab p S B := ⟨by simpa [part_part] using Par.tri_mem tri, by simp [part_part]⟩
      have k₁ := e b m a
      simp only [map_mul, ← mul_assoc, Ginv _ hb] at k₁ ⊢
      rw [map_zsmul, smul_comm, k₁]
    · have T : Filter.Tendsto (fun y => x * part S y * x⁻¹) (𝓝 1) (𝓝 1) :=
        Continuous.tendsto' ((continuous_const.mul (continuous_part S)).mul continuous_const) _ _ (by simp)
      filter_upwards [T.eventually iG.smooth, c] with y hy hy' a
      rw [hy' a]
      have := hy (x * part S a)
      simp only [mul_assoc, inv_mul_cancel_left] at this
      rw [map_mul, this]
  · simp only [un u m, Ginv a (show part Sᶜ u ∈ stab p S B from ⟨by simp [part_part], by simpa [part_part] using part_mem_cong _ m⟩)]
  · filter_upwards [iG.smooth, sm] with y hy hy' a
    rw [hy a, hy' a]
  · simp only [gZ' a m, F]
    split_ifs with h <;> simp [h]

theorem hyp (hδ : IsChar p S δ) (le : B.V ⊆ wild p K) {A₁ A : Set (Pos K)} (s₁ : X.IsSupp S A₁) (sA : X.IsSupp S A)
    (j₁ : B.Inv X A₁) (jA : B.Inv X A) (le₁ : A₁ ⊆ A) (one : OneKey S B A₁ A) {I₀ : Pos K} {k : ℕ} (hI : I₀ ∈ A \ A₁)
    (k0 : 0 < k) (kN : k < N) (fam : ∀ v, I₀ v ⊆ .range N ∧ (I₀ v).card = k) :
    Hyp X S (cong p K N) (indSub (parRel X S δ B) V) A₁ A k := by
  have fin : B.V.Finite := hδ.lev.finite.subset (le.trans hδ.lev.wild)
  obtain ⟨v, hv⟩ := (ArtinAllFields.Cx.EpsilonCharacter.wild_nonempty (p := p) (K := K)).mono hδ.lev.wild
  have back (G : CoordSubspace K N) (a : GA K N) (ha : X.Allows A G a) (na : ¬ X.Allows A₁ G a) : Module.finrank K G = k := by
    simp only [Side.Allows, not_or] at na
    obtain ⟨n₀, n₁, n₂⟩ := na
    have m := (ha.resolve_left n₀).resolve_left n₁
    have pos : 0 < Module.finrank K G := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 n₀)
    have lt : Module.finrank K G < N := by simpa using Submodule.finrank_lt n₁
    have e := (one _ ⟨m, n₂⟩ _ hI ⟨_, pos, lt, fun w => ⟨EndAndLeviPositions.pos_subset .., EndAndLeviPositions.card_pos ..⟩⟩ ⟨k, k0, kN, fam⟩ v hv).1
    rw [← EndAndLeviPositions.card_pos X G a v, e]
    exact (fam v).2
  refine ⟨le₁, kN.le, back, fun {s} hs sh {f} hf => ?_⟩
  have cl : IsClosed (X.alive A s) := by
    simp only [Side.alive, Set.ofPred_forall]
    exact isClosed_iInter fun F => isClosed_iInter fun _ => X.isClosed_allows hδ.lev.finite sA F
  obtain ⟨g, hg, gZ, gZ'⟩ := split fin (Z := {x | X.Allows A₁ (EndAndLeviPositions.stp N K k) x}) (Z' := X.alive A s)
    (X.isClosed_allows hδ.lev.finite s₁ _) cl (fun a m h hh => allows_stab fin s₁ j₁ hh m)
    (fun a m h hh F g => allows_stab fin sA jA hh (m F g)) hf.1
    fun a m m' => hf.2 a (by rw [alive_set_eq le₁ kN.le back hs sh]; exact ⟨m', m⟩)
  exact ⟨g, ⟨hg, gZ⟩, fun a m => sub_eq_zero.2 (gZ' a m).symm⟩

end block

end StratumShapiroLemma

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
open CategoryTheory

set_option linter.unusedVariables false in
theorem shapiro_key {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)}
    {δ : Fin N → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) (B : Blk N M K) (le : B.V ⊆ wild p K) (V : Rep.{0} R (GA K M)) (hV : IsSmoothRep V)
    {A₁ A : Set (Pos K)} (s₁ : X.IsSupp S A₁) (sA : X.IsSupp S A) (j₁ : B.Inv X A₁) (jA : B.Inv X A) (le₁ : A₁ ⊆ A)
    (one : OneKey S B A₁ A) {I₀ : Pos K} {k : ℕ} (hI : I₀ ∈ A \ A₁) (k0 : 0 < k) (kN : k < N)
    (fam : ∀ v, I₀ v ⊆ .range N ∧ (I₀ v).card = k) :
    (flatB X (blockCoefficients X S δ B V) A₁ A k).Valid ∧
      (flatB X (blockCoefficients X S δ B V) A₁ A k).IsMap (X.rel (blockCoefficients X S δ B V) A₁ A) Subtype.val id id ∧
      Function.Bijective ((flatB X (blockCoefficients X S δ B V) A₁ A k).map (X.rel (blockCoefficients X S δ B V) A₁ A) id id) :=
  ⟨StratumShapiroLemma.valid_flat, StratumShapiroLemma.isMap_flat, StratumShapiroLemma.bijective_map (StratumShapiroLemma.hyp hδ le s₁ sA j₁ jA le₁ one hI k0 kN fam)⟩

end ArtinAllFieldsProofs.StrataBlockAnnihilation
