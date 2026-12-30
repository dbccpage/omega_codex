import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Properties
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

section
variable {P Q : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [TotallyDisconnectedSpace Q] [T2Space Q]

theorem zp_hat_of_eq_zpow (g : P) (n : Multiplicative ℤ) :
    zp g (Hat.of n) = g ^ (Multiplicative.toAdd n) := by
  rw [zp, Hat.lift_of]; rfl

theorem map_profinite_pow (f : P →ₜ* Q) (g : P) (m : ProfiniteInt₃) : f (zp g m) = zp (f g) m := by
  have := Hat.ext (G := Multiplicative ℤ) (f := fun m => f (zp g m)) (g := fun m => zp (f g) m)
    (f.continuous.comp (Hat.lift _).continuous) (Hat.lift _).continuous
    (fun n => by simp only [zp_hat_of_eq_zpow, map_zpow])
  exact congrFun this m

theorem map_oddPow (f : P →ₜ* Q) (g : P) (m : ProfiniteInt₃) : f (lp g m) = lp (f g) m := by
  simp only [lp, map_mul, map_profinite_pow]
end

theorem profiniteInt_mul_comm (a b : ProfiniteInt₃) : a * b = b * a := by
  have h1 : ∀ n : Multiplicative ℤ, ∀ a : ProfiniteInt₃, a * Hat.of n = Hat.of n * a := by
    intro n
    have := Hat.ext (G := Multiplicative ℤ) (f := fun a : ProfiniteInt₃ => a * Hat.of n)
      (g := fun a => Hat.of n * a) (continuous_id.mul continuous_const)
      (continuous_const.mul continuous_id) (fun k => by simp only [← map_mul, mul_comm])
    exact fun a => congrFun this a
  have := Hat.ext (G := Multiplicative ℤ) (f := fun b : ProfiniteInt₃ => a * b) (g := fun b => b * a)
    (continuous_const.mul continuous_id) (continuous_id.mul continuous_const) (fun n => h1 n a)
  exact congrFun this b

theorem mul_zp₂ (a1 a2 b : ProfiniteInt₃) : zp (a1 * a2) b = zp a1 b * zp a2 b := by
  have := Hat.ext (G := Multiplicative ℤ) (f := fun b : ProfiniteInt₃ => zp (a1 * a2) b)
    (g := fun b => zp a1 b * zp a2 b)
    (Hat.lift _).continuous ((Hat.lift _).continuous.mul (Hat.lift _).continuous)
    (fun n => by simp only [zp_hat_of_eq_zpow]; exact Commute.mul_zpow (profiniteInt_mul_comm a1 a2) _)
  exact congrFun this b

theorem multiplicative_zpow_toAdd_comm (g n : Multiplicative ℤ) :
    g ^ (Multiplicative.toAdd n) = n ^ (Multiplicative.toAdd g) := by
  apply Multiplicative.toAdd.injective
  simp [toAdd_zpow, mul_comm]

theorem hat_of_zp_eq_zpow (n : Multiplicative ℤ) (b : ProfiniteInt₃) :
    zp (Hat.of n) b = b ^ (Multiplicative.toAdd n) := by
  have := Hat.ext (G := Multiplicative ℤ) (f := fun b : ProfiniteInt₃ => zp (Hat.of n) b)
    (g := fun b => b ^ (Multiplicative.toAdd n)) (Hat.lift _).continuous (continuous_zpow _)
    (fun k => by simp only [zp_hat_of_eq_zpow, ← map_zpow, multiplicative_zpow_toAdd_comm])
  exact congrFun this b

theorem profinitePow_mem_openSubgroup_key (N : Subgroup ProfiniteInt₃) (hN : IsOpen (N : Set ProfiniteInt₃)) (x : ProfiniteInt₃) (hx : x ∈ N) (a : ProfiniteInt₃) :
    zp a x ∈ N := by
  have hC : IsClosed (N : Set ProfiniteInt₃) := N.isClosed_of_isOpen hN
  have s1 : ∀ n : Multiplicative ℤ, Hat.of n ∈ N → ∀ a : ProfiniteInt₃, a ^ (Multiplicative.toAdd n) ∈ N := by
    intro n hn a
    refine Hat.dense.induction_on (p := fun a : ProfiniteInt₃ => a ^ (Multiplicative.toAdd n) ∈ N) a
      (hC.preimage (continuous_zpow _)) (fun g => ?_)
    show (Hat.of g) ^ (Multiplicative.toAdd n) ∈ N
    rw [← map_zpow, multiplicative_zpow_toAdd_comm, map_zpow]
    exact N.zpow_mem hn _
  have hT : IsOpen {y : ProfiniteInt₃ | zp a y ∈ N} := hN.preimage (Hat.lift _).continuous
  have hO : IsOpen ((N : Set ProfiniteInt₃) ∩ {y | x⁻¹ * y ∈ {y : ProfiniteInt₃ | zp a y ∈ N}}) :=
    hN.inter (hT.preimage (continuous_const.mul continuous_id))
  obtain ⟨g, hg1, hg2⟩ := Hat.dense.exists_mem_open hO ⟨x, hx, by
    show zp a (x⁻¹ * x) ∈ N
    rw [inv_mul_cancel, zp, map_one]; exact N.one_mem⟩
  have e1 : zp a (Hat.of g) ∈ N := by rw [zp_hat_of_eq_zpow]; exact s1 g hg1 a
  have e2 : zp a (x⁻¹ * Hat.of g) ∈ N := hg2
  have e : zp a x = zp a (Hat.of g) * (zp a (x⁻¹ * Hat.of g))⁻¹ := by
    simp only [zp, map_mul, map_inv, inv_inv, mul_inv_rev, mul_inv_cancel_left]
  rw [e]; exact N.mul_mem e1 (N.inv_mem e2)

theorem continuous_profiniteInt_pow_base (b : ProfiniteInt₃) : Continuous (fun a : ProfiniteInt₃ => zp a b) := by
  let h : ProfiniteInt₃ →* ProfiniteInt₃ := MonoidHom.mk' (fun a => zp a b) (fun a1 a2 => mul_zp₂ a1 a2 b)
  change Continuous h
  refine continuous_of_continuousAt_one h ?_
  rw [ContinuousAt, map_one]
  refine Filter.tendsto_def.2 fun U hU => ?_
  obtain ⟨V, hVU, hV, h1V⟩ := mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV h1V
  let N0 : Subgroup ProfiniteInt₃ := N.toOpenSubgroup.toSubgroup
  have hN0 : IsOpen (N0 : Set ProfiniteInt₃) := N.toOpenSubgroup.isOpen'
  have hsub : (N0 : Set ProfiniteInt₃) ⊆ U := fun z hz => hVU (hN hz)
  have hO : IsOpen {c : ProfiniteInt₃ | c⁻¹ * b ∈ N0} := hN0.preimage (continuous_inv.mul continuous_const)
  obtain ⟨g, hg⟩ := Hat.dense.exists_mem_open hO ⟨b, by
    show b⁻¹ * b ∈ N0
    rw [inv_mul_cancel]; exact N0.one_mem⟩
  have hA : IsOpen {a : ProfiniteInt₃ | a ^ (Multiplicative.toAdd g) ∈ N0} := hN0.preimage (continuous_zpow _)
  refine Filter.mem_of_superset (hA.mem_nhds (by show (1 : ProfiniteInt₃) ^ _ ∈ N0; rw [one_zpow]; exact N0.one_mem))
    fun a ha => hsub ?_
  have e : h a = zp a (Hat.of g) * zp a ((Hat.of g)⁻¹ * b) := by
    show zp a b = _
    simp only [zp, map_mul, map_inv, mul_inv_cancel_left]
  rw [e, zp_hat_of_eq_zpow]
  exact N0.mul_mem ha (profinitePow_mem_openSubgroup_key N0 hN0 _ hg a)

theorem zp_comm₂ (a b : ProfiniteInt₃) : zp a b = zp b a := by
  have := Hat.ext (G := Multiplicative ℤ) (f := fun a : ProfiniteInt₃ => zp a b) (g := fun a => zp b a)
    (continuous_profiniteInt_pow_base b) (Hat.lift _).continuous (fun n => by
      simp only [hat_of_zp_eq_zpow, zp_hat_of_eq_zpow])
  exact congrFun this a

theorem oddPow_eq_profinitePow_oddPow_one (k m : ProfiniteInt₃) :
    lp k m = zp (lp (Hat.of (Multiplicative.ofAdd (1 : ℤ)) : ProfiniteInt₃) m) k := by
  have hf : Hat.lift (zpowersHom ProfiniteInt₃ k) (Hat.of (Multiplicative.ofAdd (1 : ℤ))) = k := by
    rw [Hat.lift_of]; simp
  have := map_oddPow (Hat.lift (zpowersHom ProfiniteInt₃ k)) (Hat.of (Multiplicative.ofAdd (1 : ℤ))) m
  rw [hf] at this
  rw [← this, zp_comm₂]; rfl

theorem moduli_fin_two_eq₂ (p q : M (Fin 2)) : p = q := by
  refine Quotient.inductionOn₂ p q fun a b => Quotient.sound ?_
  show ∃ c d : ℂ, c ≠ 0 ∧ ∀ i, b.1 i = c * a.1 i + d
  have ha : a.1 1 - a.1 0 ≠ 0 := sub_ne_zero.2 fun h => absurd (a.2 h) (by decide)
  have hb : b.1 1 - b.1 0 ≠ 0 := sub_ne_zero.2 fun h => absurd (b.2 h) (by decide)
  refine ⟨(b.1 1 - b.1 0) / (a.1 1 - a.1 0), b.1 0 - (b.1 1 - b.1 0) / (a.1 1 - a.1 0) * a.1 0,
    div_ne_zero hb ha, Fin.forall_fin_two.2 ⟨by ring, by field_simp; ring⟩⟩

theorem exists_oddPow_eq_generator (hB : Base) (m : ProfiniteInt₃) (B : Fam) (hs : Sys m B) :
    ∃ k : ProfiniteInt₃, lp k m = Hat.of (Multiplicative.ofAdd (1 : ℤ)) := by
  have hx : (1 / 2 : ℂ) ∉ Set.range a01.1 := by
    rintro ⟨i, hi⟩
    fin_cases i <;> simp [a01] at hi
  let x : PuncturedLine a01 := ⟨1 / 2, hx⟩
  obtain ⟨c, hc, -, -, hbij⟩ := hB.fr 2 a01 x
  have hex := hB.ex (Fin 2) a01 x x
  let F : F2 →ₜ* G (PuncturedLine a01) := Hat.lift (FreeGroup.lift c)
  let Φ : F2 →ₜ* G (M (Option (Fin 2))) := (profinitePathMap (inc a01)).comp F
  have hΦ : ∀ w, Φ w = profinitePathMap (inc a01) (F w) := fun w => rfl
  have htriv : ∀ g : G (M (Option (Fin 2))), profinitePathMap (fg Function.Embedding.some) g = 1 :=
    gmap_eq_one_of_const _ (fg Function.Embedding.some (inc a01 x)) (fun _ => moduli_fin_two_eq₂ _ _)
  have hΦmem : ∀ w, Φ w ∈ P (inc a01 x) (inc a01 x) :=
    fun w => (hex.mapsTo (hbij.mapsTo (Set.mem_univ w))).1
  have hΦinj : Function.Injective Φ := fun w w' h =>
    hbij.injOn (Set.mem_univ w) (Set.mem_univ w')
      (hex.injOn (hbij.mapsTo (Set.mem_univ w)) (hbij.mapsTo (Set.mem_univ w')) h)
  have hΦsurj : ∀ g ∈ P (inc a01 x) (inc a01 x), ∃ w, Φ w = g := by
    intro g hg
    obtain ⟨y, hy, rfl⟩ := hex.surjOn ⟨hg, htriv g⟩
    obtain ⟨w, -, rfl⟩ := hbij.surjOn hy
    exact ⟨w, rfl⟩
  have hBb := hs.bij (Option (Fin 2)) (inc a01 x) (inc a01 x)
  choose β hβ using fun w => hΦsurj _ (hBb.mapsTo (hΦmem w))
  have hβc : Continuous β := by
    refine (Φ.continuous.isClosedEmbedding hΦinj).isEmbedding.continuous_iff.2 ?_
    convert (B (Option (Fin 2))).continuous.comp Φ.continuous using 1
    funext w; exact hβ w
  have hβm : ∀ w w', β (w * w') = β w * β w' := fun w w' =>
    hΦinj (by rw [hβ, map_mul, map_mul, map_mul, hβ, hβ])
  let βc : F2 →ₜ* F2 := { toMonoidHom := MonoidHom.mk' β hβm, continuous_toFun := hβc }
  let χ : F2 →ₜ* ProfiniteInt₃ := ev (Hat.of (Multiplicative.ofAdd (1 : ℤ))) 1
  let Λ : ProfiniteInt₃ →ₜ* ProfiniteInt₃ := Hat.lift (zpowersHom ProfiniteInt₃ (lp (Hat.of (Multiplicative.ofAdd (1 : ℤ)) : ProfiniteInt₃) m))
  have hgen : ∀ i : Fin 2,
      χ (β (Hat.of (FreeGroup.of i))) = Λ (χ (Hat.of (FreeGroup.of i))) := by
    intro i
    have hFw : F (Hat.of (FreeGroup.of i)) = c i := by simp [F, Hat.lift_of]
    have htw : IsClusterTwist {none, some i} (inc a01 x) (Φ (Hat.of (FreeGroup.of i))) := by
      rw [hΦ, hFw]; exact ((hB.on (Fin 2)).2 a01 x).2.2.1 i (c i) (hc i).2
    obtain ⟨d, hd, hBd⟩ := hs.tw (Option (Fin 2)) {none, some i} (inc a01 x) _ htw
    obtain ⟨wd, rfl⟩ := hΦsurj d (mem_Pi.1 hd)
    have e : β (Hat.of (FreeGroup.of i)) = wd * lp (Hat.of (FreeGroup.of i)) m * wd⁻¹ :=
      hΦinj (by rw [hβ, hBd, map_mul, map_mul, map_inv, map_oddPow])
    rw [e, map_mul, map_mul, map_inv, profiniteInt_mul_comm (χ wd), mul_inv_cancel_right, map_oddPow,
      oddPow_eq_profinitePow_oddPow_one]
    rfl
  have hall : χ.comp βc = Λ.comp χ := by
    have h1 : (χ.comp βc).toMonoidHom.comp Hat.of = (Λ.comp χ).toMonoidHom.comp Hat.of :=
      FreeGroup.ext_hom _ _ fun i => hgen i
    exact DFunLike.ext' (Hat.ext (χ.comp βc).continuous (Λ.comp χ).continuous
      fun y => DFunLike.congr_fun h1 y)
  have hβs : ∀ w', ∃ w, β w = w' := by
    intro w'
    obtain ⟨g, hg, hg'⟩ := hBb.surjOn (hΦmem w')
    obtain ⟨w, rfl⟩ := hΦsurj g hg
    exact ⟨w, hΦinj (by rw [hβ, hg'])⟩
  obtain ⟨w0, hw0⟩ := hβs (Hat.of (FreeGroup.of 0))
  refine ⟨χ w0, ?_⟩
  have h2 := DFunLike.congr_fun hall w0
  change χ (β w0) = Λ (χ w0) at h2
  rw [hw0] at h2
  rw [oddPow_eq_profinitePow_oddPow_one]
  change Λ (χ w0) = _
  rw [← h2]
  simp [χ, ev, Hat.lift_of]

end PadicSections.GrothendieckTeichmullerTheory
