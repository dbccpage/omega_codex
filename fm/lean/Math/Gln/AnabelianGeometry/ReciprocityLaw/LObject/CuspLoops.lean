import Gln.AnabelianGeometry.ReciprocityLaw.LObject.CuspRelation
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.FoxCocycles

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Cusp
open Set Topology

variable {G H : Type} [Group G] [Group H] {ℓ : ℕ} [Fact ℓ.Prime] {g n : ℕ} {a b : Fin g → G}
  {c : Fin n → G} {x y z : G} {t t' : ℤ_[ℓ]} {ψ : G → ℚ_[ℓ]}

variable (c) in
def loops : Set G := {x | ∃ i d, d⁻¹ * c i * d = x}

theorem mem_loops (i : Fin n) : c i ∈ loops c := ⟨i, 1, by simp⟩

theorem conj_mem_loops (hx : x ∈ loops c) (d : G) : d * x * d⁻¹ ∈ loops c := by
  obtain ⟨i, e, rfl⟩ := hx
  exact ⟨i, e * d⁻¹, by group⟩

variable [TopologicalSpace G] [TopologicalSpace H]

def IsPower (z y : G) (t : ℤ_[ℓ]) : Prop :=
  (z, t) ∈ closure (range fun m : ℤ => (y ^ m, (m : ℤ_[ℓ])))

theorem IsPower.apply (h : IsPower z y t) (hψ : IsHomogeneous ψ) : ψ z = t * ψ y := by
  have hc : IsClosed {w : G × ℤ_[ℓ] | ψ w.1 = w.2 * ψ y} :=
    isClosed_eq hψ.continuous.fst' (continuous_subtype_val.snd'.mul continuous_const)
  exact closure_minimal (range_subset_iff.2 fun m => by simpa using hψ.map_zpow y m) hc h

theorem isPower_map_iff (f : G →* H) (hf : IsInducing f) :
    IsPower (f z) (f y) t ↔ IsPower z y t := by
  rw [IsPower, IsPower, (hf.prodMap .id).closure_eq_preimage_closure_image, ← range_comp]
  simp [Function.comp_def]

variable (c) in
def HasExponent (z : G) (t : ℤ_[ℓ]) : Prop :=
  ∃ y ∈ loops c, ∀ ψ : G → ℚ_[ℓ], IsHomogeneous ψ → ψ z = t * ψ y

theorem IsPower.hasExponent (h : IsPower z y t) (hy : y ∈ loops c) : HasExponent c z t :=
  ⟨y, hy, fun _ => h.apply⟩

theorem hasExponent_one (hy : y ∈ loops c) : HasExponent c y (1 : ℤ_[ℓ]) := ⟨y, hy, by simp⟩

variable [IsTopologicalGroup G]

theorem IsPower.conj (h : IsPower z y t) (d : G) : IsPower (d * z * d⁻¹) (d * y * d⁻¹) t :=
  (isPower_map_iff (MulAut.conj d).toMonoidHom
    ((Homeomorph.mulLeft d).trans (.mulRight d⁻¹)).isInducing).2 h

variable (ℓ) in
theorem mem_closure_iff_isPower :
    z ∈ (Subgroup.zpowers y).topologicalClosure ↔ ∃ t : ℤ_[ℓ], IsPower z y t := by
  have := isClosedMap_fst_of_compactSpace.closure_image_eq_of_continuous continuous_fst
    (range fun m : ℤ => (y ^ m, (m : ℤ_[ℓ])))
  rw [← range_comp] at this
  exact (Set.ext_iff.1 this z).trans (by simp [IsPower])

variable [CompactSpace G]

theorem isClosed_hasExponent : IsClosed {w : G × ℤ_[ℓ] | HasExponent c w.1 w.2} := by
  have : IsClosed {v : (G × ℤ_[ℓ]) × Fin n × G | ∀ ψ : G → ℚ_[ℓ], IsHomogeneous ψ →
      ψ v.1.1 = v.1.2 * ψ (v.2.2⁻¹ * c v.2.1 * v.2.2)} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun ψ => isClosed_iInter fun h => isClosed_eq h.continuous.fst'.fst'
      (continuous_subtype_val.snd'.fst'.mul (h.continuous.comp (by fun_prop)))
  convert isClosedMap_fst_of_compactSpace _ this
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, d, rfl⟩, h⟩
    exact ⟨(w, i, d), h, rfl⟩
  · rintro ⟨v, h, rfl⟩
    exact ⟨_, ⟨_, _, rfl⟩, h⟩

variable [TotallyDisconnectedSpace G] (h : IsSurfacePresentation a b c)
include h

theorem exists_isAdditiveOn {U : Subgroup G} (hU : IsOpen (U : Set G)) [Fintype (G ⧸ U)]
    (γ : Fin n → G ⧸ U → ℚ_[ℓ]) (hγ : ∀ i s, γ i (c i • s) = γ i s) (hs : ∑ i, ∑ s, γ i s = 0) :
    ∃ ψ, IsAdditiveOn U ψ ∧ ∀ i (d : G), ψ (d⁻¹ * c i * d) = γ i d := by
  classical
  have := QuotientGroup.discreteTopology hU
  obtain ⟨m, h0, hm⟩ := exists_forall_zpow_mem (ℓ := ℓ) U
  obtain ⟨f, hc, hf, hi⟩ := FoxCocycles.exists_cocycle_of_cusps (t := γ) h fun w hw => by
    have : w = fun _ => w (1 : G) := funext fun s => by simpa using hw s.out (1 : G)
    rw [this]
    simp only [dotProduct, ← Finset.sum_mul, hs, zero_mul]
  have hf1 (s) : f 1 s = 0 := by simpa using hf 1 1 s
  refine ⟨_, isAdditiveOn_extend hm (φ := fun u => f u (1 : G))
    ((continuous_apply _).comp (hc.comp continuous_subtype_val)) fun u v => ?_, fun i d => ?_⟩
  · have : v.1 • ((1 : G) : G ⧸ U) = (1 : G) := QuotientGroup.eq.2 (by simp)
    simp only [Subgroup.coe_mul, hf u v, this]
  obtain ⟨w, hw⟩ := hi i
  have hp (k : ℤ) : ∀ s, f (c i ^ k) s = k * γ i s + (w (c i ^ k • s) - w s) := by
    have step (k : ℤ) (s) : f (c i ^ (k + 1)) s - ((k + 1) * γ i s + (w (c i ^ (k + 1) • s) - w s)) =
        f (c i ^ k) (c i • s) - (k * γ i (c i • s) + (w (c i ^ k • c i • s) - w (c i • s))) := by
      rw [zpow_add_one, hf, hw, hγ, mul_smul]
      ring
    induction k with
    | zero => simp [hf1]
    | succ k ih => exact fun s => by simpa [ih, sub_eq_zero, -zpow_natCast] using step k s
    | pred k ih =>
      refine (MulAction.surjective (c i)).forall.2 fun s => sub_eq_zero.1 ?_
      rw [← step, sub_add_cancel, ih]
      simp
  have hd := hf d⁻¹ d (1 : G)
  rw [inv_mul_cancel, hf1] at hd
  rw [div_eq_iff h0]
  dsimp only
  rw [inv_conj_zpow, hf, hf, hp, zpow_smul_eq_self hm]
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at hd ⊢
  linear_combination -hd

theorem exists_isAdditiveOn_top (γ : Fin n → ℚ_[ℓ]) (hs : ∑ i, γ i = 0) :
    ∃ ψ, IsAdditiveOn ⊤ ψ ∧ ∀ i (d : G), ψ (d⁻¹ * c i * d) = γ i := by
  let _ := Fintype.ofFinite (G ⧸ (⊤ : Subgroup G))
  exact exists_isAdditiveOn h (U := ⊤) isOpen_univ (fun i _ => γ i) (fun _ _ => rfl)
    (by rw [Finset.sum_comm, hs, Finset.sum_const_zero])

variable (hgn : 2 < 2 * g + n)
include hgn

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem exists_three_cusps (hn : 0 < n) :
    ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧ (∀ i, c i ∈ U) ∧ 3 ≤ n * U.index := by
  obtain _ | g := g
  · exact ⟨⊤, inferInstance, isOpen_univ, fun _ => trivial, by rw [Subgroup.index_top]; omega⟩
  obtain ⟨f, ⟨hf, ha, -, hc⟩, -⟩ :=
    h.2 (Multiplicative (ZMod 3)) (fun _ => .ofAdd 1) 1 (fun _ => 1) (by simp [surfaceWord])
  have : f.range = ⊤ := f.range_eq_top.2 fun k =>
    ⟨a 0 ^ k.toAdd.val, by rw [map_pow, show f (a 0) = _ from congrFun ha 0]; revert k; decide⟩
  refine ⟨f.ker, inferInstance, hf.isOpen_fiber 1, congrFun hc, ?_⟩
  rw [Subgroup.index_ker, this, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]
  omega

theorem exists_eq_one (hx : x ∈ loops c) (hy : y ∈ loops c) :
    ∃ ψ : G → ℚ_[ℓ], IsHomogeneous ψ ∧ ψ x = 1 ∧ ψ y = 1 := by
  classical
  obtain ⟨i, d, rfl⟩ := hx
  obtain ⟨j, e, rfl⟩ := hy
  obtain ⟨U, hN, hU, hc, h3⟩ := exists_three_cusps h hgn i.pos
  have := U.quotient_finite_of_isOpen hU
  let _ := Fintype.ofFinite (G ⧸ U)
  obtain ⟨k, hi, hj⟩ := ENat.exists_ne_ne_of_three_le (α := Fin n × G ⧸ U)
    (by rw [ENat.card_eq_coe_natCard, Nat.card_prod, Nat.card_fin]; exact_mod_cast h3) (i, d) (j, e)
  have hs (i) (s : G ⧸ U) : c i • s = s := by
    induction s using QuotientGroup.induction_on
    simpa using hc i
  obtain ⟨ψ, hψ, he⟩ := exists_isAdditiveOn (ℓ := ℓ) h hU
    (fun i s => 1 - if k = (i, s) then (Fintype.card (Fin n × G ⧸ U) : ℚ_[ℓ]) else 0)
    (fun i s => by rw [hs]) (by rw [← Fintype.sum_prod_type']; simp)
  exact ⟨ψ, hψ.1, by simp [he, hi], by simp [he, hj]⟩

theorem HasExponent.unique (ht : HasExponent c z t) (ht' : HasExponent c z t') : t = t' := by
  obtain ⟨y, hy, ht⟩ := ht
  obtain ⟨y', hy', ht'⟩ := ht'
  obtain ⟨ψ, hψ, h1, h1'⟩ := exists_eq_one (ℓ := ℓ) h hgn hy hy'
  exact PadicInt.ext (by simpa [h1, h1'] using (ht ψ hψ).symm.trans (ht' ψ hψ))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Cusp
