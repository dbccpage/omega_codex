import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.FieldExtensionUniqueness
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzMeasureFieldExtension
open ArtinSoluble ArtinSoluble.Z Polynomial Filter Function Pointwise

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {B : Base p} {π π₁ π₀ π₀₁ : Form} {S T : Set QPlace}
  {G G₁ : Subgroup GQ} {ψ : GQ → ℂ_[p]}

theorem katz_spec {s : Bool} (h : ∃ θ, B.IsKatz s π S (B.P s) θ) : B.IsKatz s π S (B.P s) (B.katz s π S) :=
  Classical.epsilon_spec h

theorem katz_false (Z : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) (le : π.G ≤ B.E) (h : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (e : π₀.G = π.G)
    (a : π.IsPadicAvatar B.ι ψ) (m : B.IsModulus false π.G S (B.P false)) :
    B.IsKatz false π S (B.P false) (B.katz false π S) ∧
    ∀ f, IsFn π.G S f → B.katz false π S f = B.katz false π₀ (S ∪ ram π.G ψ) (ψ * f) := by
  have E := (exists_katz Z le h e a m).2
  exact ⟨katz_spec ⟨_, E⟩, fun f hf => unique_katz Z le h e a m (katz_spec ⟨_, E⟩) E hf⟩

theorem isFinPl_res (h : IsFinitePlaceSet G S) (le : G₁ ≤ G) : IsFinitePlaceSet G₁ S := ⟨fun g hg => h.stable g (le hg), h.finite⟩

theorem isModulus_res {s : Bool} (m : B.IsModulus s G S T) (le : G₁ ≤ G) : B.IsModulus s G₁ S T :=
  ⟨isFinPl_res m.finS le, isFinPl_res m.finT le, m.P_sub, m.sub, m.ConjugatePlaces_subset⟩

theorem mem_of_forall {I : Type} [Fintype I] {α : I → GQ → ℂ_[p]} (le : G₁ ≤ G) (o : IsOpen (G₁ : Set GQ))
    (card : Fintype.card I = G₁.relIndex G) (hα : ∀ i, IsChar G S (α i) ∧ ∀ g ∈ G₁, α i g = 1)
    (inj : ∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g) {g : GQ} (hg : g ∈ G) (h1 : ∀ i, α i g = 1) : g ∈ G₁ := by
  let N : Subgroup GQ :=
    { carrier := {g | g ∈ G ∧ ∀ i, α i g = 1}
      one_mem' := ⟨one_mem _, fun i => (hα i).1.one⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, fun i => by rw [(hα i).1.mul x hx.1 y hy.1, hx.2, hy.2, one_mul]⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, fun i => by
        have := (hα i).1.mul x hx.1 x⁻¹ (inv_mem hx.1)
        rwa [mul_inv_cancel, (hα i).1.one, hx.2, one_mul, eq_comm] at this⟩ }
  have l₁ : G₁ ≤ N := fun x hx => ⟨le hx, fun i => (hα i).2 x hx⟩
  have l₂ : N ≤ G := fun x hx => hx.1
  have := G₁.quotient_finite_of_isOpen o
  have ne : G₁.relIndex G ≠ 0 := fun z =>
    Subgroup.index_ne_zero_of_finite (H := G₁) (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.relIndex_dvd_index_of_le le))
  have mul := Subgroup.relIndex_mul_relIndex G₁ N G l₁ l₂
  have : Finite (G ⧸ N.subgroupOf G) := Nat.finite_of_card_ne_zero
    fun z => ne (by rw [← mul, show N.relIndex G = 0 from z, mul_zero])
  let φ : I → G →* ℂ_[p] := fun i =>
    { toFun := fun x => α i x
      map_one' := (hα i).1.one
      map_mul' := fun x y => (hα i).1.mul x x.2 y y.2 }
  have φi : Injective φ := fun i j e => by_contra fun n => by
    obtain ⟨x, hx, d⟩ := inj i j n
    exact d (DFunLike.congr_fun e ⟨x, hx⟩)
  let ψ : I → G ⧸ N.subgroupOf G → ℂ_[p] := fun i q => φ i q.out
  have li : LinearIndependent ℂ_[p] ψ := by
    refine LinearIndependent.of_comp (LinearMap.funLeft ℂ_[p] ℂ_[p] (QuotientGroup.mk (s := N.subgroupOf G))) ?_
    have l : LinearIndependent ℂ_[p] fun i => (φ i : G → ℂ_[p]) := (linearIndependent_monoidHom G ℂ_[p]).comp φ φi
    convert l using 1
    funext i x
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf G) x
    have hb' : φ i b.1 = 1 := (Subgroup.mem_subgroupOf.1 b.2).2 i
    show φ i (x : G ⧸ N.subgroupOf G).out = φ i x
    rw [hb, map_mul, hb', mul_one]
  have := Fintype.ofFinite (G ⧸ N.subgroupOf G)
  have c := li.fintype_card_le_finrank
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card (α := G ⧸ N.subgroupOf G), card] at c
  change G₁.relIndex G ≤ N.relIndex G at c
  have one : G₁.relIndex N = 1 := by
    rcases Nat.lt_or_ge (G₁.relIndex N) 2 with h | h
    · rcases Nat.eq_zero_or_pos (G₁.relIndex N) with z | z
      · exact absurd (by rw [← mul, z, zero_mul]) ne
      · omega
    · have := Nat.mul_le_mul_right (N.relIndex G) h
      omega
  exact Subgroup.relIndex_eq_one.1 one ⟨hg, h1⟩

theorem isBaseChange_of_isTriv (h : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (h₁ : ArtinAllFieldsProofs.Z.G.IsTriv π₀₁) (le : π₀₁.G ≤ π₀.G) : π₀.IsBC π₀₁ :=
  ⟨le, .of_forall fun v => ⟨{1}, by simp [ofRoots, h.2 v], by simp [ofRoots, h₁.2 v]⟩⟩

theorem isPadicAvatar_baseChange (bc : π.IsBC π₁) (a : π.IsPadicAvatar B.ι ψ) (h : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (e : π₀.G = π.G)
    (h₁ : ArtinAllFieldsProofs.Z.G.IsTriv π₀₁) (e₁ : π₀₁.G = π₁.G) : π₁.IsPadicAvatar B.ι ψ := by
  obtain ⟨k, hk, -⟩ := alg_of a
  obtain ⟨π'', t'', -, -⟩ := ArtinSoluble.Z.PadicHeckeCharacter.exists_twist π₀₁ (e₁.symm ▸ hk.res bc.le (Form.isOpen π₁))
  have a'' := isPadicAvatar_mul_of_isTwist (isPadicAvatar_one_of_isTriv h₁) t''
  rw [one_mul] at a''
  have le : π₀₁.G ≤ π₀.G := by rw [e, e₁]; exact bc.le
  have bc' := PartialLFunctionIdentity.isBC (triv_twist h e.symm a) t'' (isBaseChange_of_isTriv h h₁ le)
  have eG : π''.G = π₁.G := t''.field.trans e₁
  have b := Form.IsBC.of_le bc bc' eG.le
  have c : π''.IsConj 1 π₁ := by
    refine ⟨fun g => by simp [eG], b.frob.mono fun v ⟨r, x, y⟩ => ?_⟩
    rw [eG, Nat.div_self (Nat.pos_of_ne_zero (Form.resDeg_ne_zero π₁ v))] at y
    simp only [pow_one, Multiset.map_id'] at y
    rw [one_smul, x, y]
  have := isPadicAvatar_up_of_isConj c a''
  have e : up (1 : GQ) ψ = ψ := funext fun g => by simp [up]
  rwa [inv_one, e] at this

theorem artin_false (Z : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) (le : G ≤ B.E) {u : ℂ_[p]}
    (hu : ∀ (π π₁ : Form) S χ, ArtinAllFieldsProofs.Z.G.IsTriv π → ArtinAllFieldsProofs.Z.G.IsTriv π₁ → π.G = G → π₁.G = G₁ →
      B.IsModulus false G S (B.P false) → IsChar G S χ → π.IsBC π₁ → ∀ (I : Type) [Fintype I] (α : I → GQ → ℂ_[p]),
      Fintype.card I = G₁.relIndex G → (∀ i, IsChar G S (α i) ∧ ∀ g ∈ G₁, α i g = 1) →
      (∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g) →
      B.katz false π₁ S χ = u ^ π.N * ∏ i, B.katz false π S (χ * α i))
    (TE : ∀ π : Form, π.N = 1 → ∃ π₀, π₀.G = π.G ∧ ArtinAllFieldsProofs.Z.G.IsTriv π₀)
    (AE : ∀ π : Form, π.N = 1 → ∃ χ, π.IsPadicAvatar B.ι χ)
    {χ : GQ → ℂ_[p]} (hN : π.N = 1) (hN₁ : π₁.N = 1) (eG : π.G = G) (eG₁ : π₁.G = G₁)
    (m : B.IsModulus false G S (B.P false)) (hχ : IsChar G S χ) (bc : π.IsBC π₁)
    (I : Type) [Fintype I] (α : I → GQ → ℂ_[p]) (card : Fintype.card I = G₁.relIndex G)
    (hα : ∀ i, IsChar G S (α i) ∧ ∀ g ∈ G₁, α i g = 1) (inj : ∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g) :
    B.katz false π₁ S χ = u ^ π.N * ∏ i, B.katz false π S (χ * α i) := by
  subst eG eG₁
  obtain ⟨π₀, e, h⟩ := TE π hN
  obtain ⟨π₀₁, e₁, h₁⟩ := TE π₁ hN₁
  obtain ⟨ψ, a⟩ := AE π hN
  have a₁ := isPadicAvatar_baseChange bc a h e h₁ e₁
  have m₁ := isModulus_res m bc.le
  obtain ⟨-, k⟩ := katz_false Z le h e a m
  obtain ⟨-, k₁⟩ := katz_false Z (bc.le.trans le) h₁ e₁ a₁ m₁
  have fn {H : Subgroup GQ} {f : GQ → ℂ_[p]} (c : IsChar H S f) : IsFn H S f :=
    ⟨c.cont, fun g hg x hx y hy => by
      rw [c.mul g hg _ (mul_mem hx hy), c.mul g hg _ (mul_mem hy hx), c.mul x hx y hy, c.mul y hy x hx, mul_comm (f x)],
      fun v hv g hg i hi hI => by rw [c.mul g hg i hi, c.unr v hv i hi hI, mul_one]⟩
  have eS : S ∪ ram π₁.G ψ = S ∪ ram π.G ψ := by
    refine Set.ext fun v => ⟨Or.imp id fun ⟨i, hi, hI, ne⟩ => ⟨i, bc.le hi, hI, ne⟩, fun hv => ?_⟩
    by_cases hS : v ∈ S
    · exact .inl hS
    obtain ⟨i, hi, hI, ne⟩ := hv.resolve_left hS
    exact .inr ⟨i, mem_of_forall bc.le (Form.isOpen π₁) card hα inj hi fun j => (hα j).1.unr v hS i hi hI, hI, ne⟩
  have mod : B.IsModulus false π.G (S ∪ ram π.G ψ) (B.P false) := by
    have := (exists_katz Z le h e a m).1
    rwa [e] at this
  have hc : IsChar π.G (S ∪ ram π.G ψ) (ψ * χ) := PadicHeckeCharacter.char_mul (char_of_ram a) (char_mono hχ Set.subset_union_left)
  have le₀ : π₀₁.G ≤ π₀.G := by rw [e, e₁]; exact bc.le
  rw [k₁ χ (fn (PadicHeckeCharacter.char_res hχ bc.le)), eS,
    hu π₀ π₀₁ _ (ψ * χ) h h₁ e e₁ mod hc (isBaseChange_of_isTriv h h₁ le₀) I α card
      (fun i => ⟨char_mono (hα i).1 Set.subset_union_left, (hα i).2⟩) inj, h.1, hN]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [k (χ * α i) (fn (PadicHeckeCharacter.char_mul hχ (hα i).1)), mul_assoc]

end ArtinAllFieldsLemmas.KatzMeasureFieldExtension
