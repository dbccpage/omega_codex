import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
variable {p : ℕ} [Fact p.Prime]
theorem v4_L (lg : StableComplementExists) {P : Type} [Group P] [TopologicalSpace P] (W : Subgroup P) [W.Normal] (iW : ¬ p ∣ W.index) (p2 : p ≠ 2) {n : ℕ} {a b : Fin n → W}
    (uq : ∀ α β, ∃! E : W → ℤ_[p], E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β)
    (T Z₀ : Submodule ℤ_[p] (W → ℤ_[p])) (hT : T ≤ HomClassModule p) (sat : ∀ E, (p : ℤ_[p]) • E ∈ T → E ∈ T) (ZT : Z₀ ≤ T) (satZ : ∀ E ∈ T, (p : ℤ_[p]) • E ∈ Z₀ → E ∈ Z₀)
    (cT : ∀ g : P, ∀ E ∈ T, E ∘ MulAut.conjNormal g ∈ T) (cZ : ∀ g : P, ∀ E ∈ Z₀, E ∘ MulAut.conjNormal g ∈ Z₀)
    (inv : ∀ g : P, ∀ E ∈ T, ∀ E' ∈ T, generatorSystemBilinForm a b (E ∘ MulAut.conjNormal g) (E' ∘ MulAut.conjNormal g) = generatorSystemBilinForm a b E E')
    (uni : ∀ E ∈ T, (∀ E' ∈ T, (p : ℤ_[p]) ∣ generatorSystemBilinForm a b E E') → ∀ d, (p : ℤ_[p]) ∣ E d)
    (iso : ∀ E ∈ Z₀, ∀ E' ∈ Z₀, generatorSystemBilinForm a b E E' = 0) (rk : Module.finrank ℤ_[p] T ≤ 2 * Module.finrank ℤ_[p] Z₀) :
    ∃ L : Submodule ℤ_[p] (W → ℤ_[p]), L ≤ T ∧ (∀ E ∈ T, ∃ z ∈ Z₀, ∃ l ∈ L, E = z + l) ∧ (∀ x ∈ Z₀, x ∈ L → x = 0) ∧ (∀ g : P, ∀ x ∈ L, x ∘ MulAut.conjNormal g ∈ L) ∧ ∀ x ∈ L, ∀ y ∈ L, generatorSystemBilinForm a b x y = 0 := by
  obtain ⟨f1, f2⟩ := v4_fin uq T hT
  let ρ : P →* Module.End ℤ_[p] T :=
    { toFun := fun g => (LinearMap.funLeft ℤ_[p] ℤ_[p] (MulAut.conjNormal g⁻¹ : W → W)).restrict fun E hE => cT g⁻¹ E hE
      map_one' := LinearMap.ext fun x => Subtype.ext (funext fun d => by
        show x.1 (MulAut.conjNormal (1 : P)⁻¹ d) = x.1 d
        simp)
      map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (funext fun d => by
        show x.1 (MulAut.conjNormal (g * h)⁻¹ d) = x.1 (MulAut.conjNormal h⁻¹ (MulAut.conjNormal g⁻¹ d))
        rw [mul_inv_rev, map_mul, MulAut.mul_apply]) }
  obtain ⟨L, cpl, hL⟩ := lg p T P ρ ((generatorSystemBilinForm a b).restrict T) (Z₀.comap T.subtype) p2
    (fun hd => iW (hd.trans (Subgroup.index_dvd_of_le fun w hw => MonoidHom.mem_ker.2 (LinearMap.ext fun x => Subtype.ext (funext fun d =>
      (homClass_conjNormal_eq_of_mul_inv_mem (hT x.2) (g := w⁻¹) (g' := 1) (by simpa using W.inv_mem hw) d).trans (by simp))))))
    (fun x => by
      show ∑ i, (x.1 (a i) * x.1 (b i) - x.1 (b i) * x.1 (a i)) = 0
      exact Finset.sum_eq_zero fun i _ => by ring)
    (v4_bij _ fun x hx => by
      have := uni x.1 x.2 fun E' hE' => hx ⟨E', hE'⟩
      choose t ht using this
      have e : (p : ℤ_[p]) • t = x.1 := funext fun d => (ht d).symm
      exact ⟨⟨t, sat t (e ▸ x.2)⟩, Subtype.ext e.symm⟩)
    (fun γ x y => inv γ⁻¹ x.1 x.2 y.1 y.2)
    (fun x => ⟨fun hx => satZ x.1 x.2 hx, fun hx => ⟨fun γ => cZ γ⁻¹ x.1 hx, fun y hy => iso x.1 hx y.1 hy⟩⟩)
    (by rw [(Submodule.comapSubtypeEquivOfLe ZT).finrank_eq]; exact rk)
  refine ⟨L.map T.subtype, Submodule.map_subtype_le _ _, fun E hE => ?_, fun x hZ hx => ?_, fun g x hx => ?_, fun x hx y hy => ?_⟩
  · have : (⟨E, hE⟩ : T) ∈ Z₀.comap T.subtype ⊔ L := cpl.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨z, hz, l, hl, e⟩ := Submodule.mem_sup.1 this
    exact ⟨z.1, hz, l.1, Submodule.mem_map_of_mem (f := T.subtype) hl, (congrArg Subtype.val e).symm⟩
  · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    rw [Submodule.disjoint_def.1 cpl.disjoint y hZ hy]
    rfl
  · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact Submodule.mem_map.2 ⟨ρ g⁻¹ y, (hL y hy).1 g⁻¹, by
      show y.1 ∘ MulAut.conjNormal (g⁻¹)⁻¹ = _
      rw [inv_inv]
      rfl⟩
  · obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Submodule.mem_map.1 hy
    exact (hL x' hx').2 y' hy'
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
