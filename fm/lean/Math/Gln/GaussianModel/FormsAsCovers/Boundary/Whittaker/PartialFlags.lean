import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.ShortVectorCount
import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.PluckerCoordinates

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp Grand.Cusp.Bessel
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] {n m : ℕ} {C : Set (GA n E)} {r : ℝ} {g u : GA n E} {k : Fin n}

structure Lies (m : ℕ) (C : Set (GA n E)) (r : ℝ) (g : GA n E) : Prop where
  det : |detPos g| ≤ r
  mem : ∃ γ ∈ pinned n _ m, ∃ c ∈ C, g = γ * c

theorem Lies.mul (h : Lies m C r g) (p : u ∈ pinned n _ m) (d : detPos u = 0) : Lies m C r (u * g) :=
  have ⟨γ, q, c, i, e⟩ := h.mem
  ⟨by rw [detPos_mul, d, zero_add]; exact h.det, _, mul_mem p q, c, i, by rw [e, mul_assoc]⟩

theorem Lies.rational (h : Lies m C r g) {γ} (p : γ ∈ pinned n E m) : Lies m C r (global γ * g) := h.mul (map_mem_pinned _ p) (detPos_global _)

theorem Lies.unipotent (h : Lies m C r g) (p : u ∈ pinned n _ 0) : Lies m C r (u * g) :=
  h.mul (pinned_mono zero_le p) (by obtain ⟨y, rfl⟩ := exists_upper p; simpa using log_detNorm (upper y))

theorem rat_cut (ξ : Fin n → E) : rat (cut k ξ) = cut k (rat ξ) := by ext1; simp [cut, apply_ite (algebraMap E (Adele E))]

theorem exists_round (p : u ∈ pinned n _ m) (ξ : Fin n → E) :
    ∃ η : Fin n → E, (∀ j : Fin n, j < m → η j = ξ j) ∧ ∀ j : Fin n, m ≤ j → (rat η ᵥ* u.1) j ∈ domain E := by
  suffices ∀ s ≤ n, ∃ η : Fin n → E, (∀ j : Fin n, j < m → η j = ξ j) ∧ ∀ j : Fin n, j < s → m ≤ j → (rat η ᵥ* u.1) j ∈ domain E by
    simpa using this n le_rfl
  intro s l
  induction s with
  | zero => exact ⟨ξ, by simp⟩
  | succ s ih =>
    obtain ⟨η, a, b⟩ := ih (by omega)
    obtain q | q := lt_or_ge s m
    · exact ⟨η, a, by omega⟩
    obtain ⟨v, d, -⟩ := existsUnique_rat (rat η ᵥ* u.1)
    refine ⟨Pi.single ⟨s, l⟩ (v ⟨s, l⟩) + η, fun j c => by simp [a j c, Pi.single_apply]; grind, fun j c x => ?_⟩
    rw [map_add, add_vecMul, Pi.add_apply, rat_single_vecMul, p ⟨s, l⟩ q j (Nat.le_of_lt_succ c)]
    split_ifs with e
    · simpa [e] using d j trivial
    · simpa using b j (by grind) x

theorem count_wedge (c : IsCompact C) {K} (ck : IsCompact K) (k : Fin n) (r) : ∃ B, ∀ g, Lies k C r g → ∀ {ι : Type} (S : Finset ι) (ξ : ι → Fin n → E),
    (cut k ∘ ξ).Injective → (∀ i ∈ S, rat (ξ i) ᵥ* wedge k g ∈ K) → S.card ≤ B * height g ^ (Module.finrank ℚ E * n) := by
  classical
  obtain ⟨Z, cz, z⟩ := exists_coords ((c.prod ck).image (continuous_unwedge (k := k)))
  obtain ⟨ρ, -, d⟩ := exists_domain_subset E
  obtain ⟨K', c', v⟩ := exists_vecMul (isCompact_univ_pi fun _ => cz.union (isCompact_cube (r := ρ))) c
  refine (count_le c' r).imp ?_
  rintro B b _ ⟨l, u, p, c, m, rfl⟩ ι S ξ inj s
  choose η e o using fun i => exists_round p (ξ i)
  rw [← Finset.card_image_of_injective S (f := η) fun i j h => inj (cut_eq_iff.2 fun x l => by rw [← e i x l, h, e j x l])]
  refine b _ l _ (Finset.forall_mem_image.2 fun i h => ?_)
  rw [Units.val_mul, ← vecMul_vecMul]
  refine v _ (fun j _ => (lt_or_ge j k).imp (fun l => ?_) fun l => d (o i j l)) c m
  have := z _ ⟨(c, rat (ξ i) ᵥ* wedge k (u * c)), ⟨m, s i h⟩, rfl⟩ j
  rw [Function.uncurry_apply_pair, wedge_mul p, ← vecMul_vecMul, unwedge_wedge, cut, ite_eq_left l] at this
  rwa [vecMul_congr p (v := rat (η i)) (w := rat (ξ i)) (fun x l => congrArg (algebraMap E _) (e i x l)) l]

theorem height_le_of_wedge (c : IsCompact C) (k : Fin n) (r) :
    ∃ (B : ℝ) (D : ℕ), ∀ g h, Lies k C r g → Lies k C r h → wedge k h = wedge k g → height g ≤ B * height h ^ D := by
  have : NeZero n := ⟨k.pos.ne'⟩
  obtain ⟨K, ck, v⟩ := exists_vecMul (isCompact_univ_pi fun _ => isCompact_cube (r := 1)) c.inv
  obtain ⟨Z, cz, z⟩ := exists_coords ck
  obtain ⟨B, b⟩ := count_wedge c ((ck.prod c).image (continuous_fst.matrix_vecMul (continuous_wedge (k := k)).snd')) k r
  obtain ⟨A, -, a⟩ := height_le_count E n r
  let T := (finite_of_isCompact cz).toFinset
  refine ⟨A * max B T.card ^ n, Module.finrank ℚ E * n * n, fun g h l l' e => ?_⟩
  rw [mul_assoc, pow_mul _ _ n, ← mul_pow]
  refine a g _ l.det fun ξ ne m s => ?_
  obtain ⟨u, p, c, i, rfl⟩ := l.mem
  have mem (j) (l : j ∈ Finset.range m) : rat (j • ξ) ᵥ* u.1 ∈ K := by
    have := v _ (fun i _ => s j (Finset.mem_range.1 l) i) _ (Set.inv_mem_inv.2 i)
    rwa [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_right] at this
  obtain ⟨x, nz, least⟩ := wellFounded_lt.has_min {x | ξ x ≠ 0} (Function.ne_iff.1 ne)
  have inj : Function.Injective fun j : ℕ => j • ξ x := fun j j' e => by simpa [nz.out] using e
  obtain q | q := lt_or_ge x k
  · have := height_pos h
    grw [← le_max_left, ← b h l' (.range m) (· • ξ) (fun j j' e => inj (cut_eq_iff.1 e x q)) fun j l => ⟨(rat (j • ξ) ᵥ* u.1, c), ⟨mem j l, i⟩, by
      rw [e, wedge_mul p, ← vecMul_vecMul]⟩, Finset.card_range]
  · grw [← one_le_height h, one_pow, mul_one, ← le_max_right, ← Finset.card_le_card_of_injOn (s := .range m) (t := T) _ (fun j l => ?_) inj.injOn,
      Finset.card_range]
    have := z _ (mem j l) x
    rw [vecMul_pinned p fun y l => by simp [not_not.1 (mt (least y) (not_not.2 (by omega)))]] at this
    exact (Set.Finite.mem_toFinset _).2 this

theorem exists_decay {f : GA n E → ℂ} (d : Decays f) (c : IsCompact C) (k : Fin n) (r) (A : ℕ) :
    ∃ B, ∀ g h, Lies k C r g → Lies k C r h → wedge k h = wedge k g → ‖f h‖ ≤ B / height g ^ A := by
  obtain ⟨B, D, b⟩ := height_le_of_wedge c k r
  obtain ⟨M, m⟩ := d (D * A)
  refine ⟨|B| ^ A * M, fun g h l l' e => ?_⟩
  have := height_pos g
  have := height_pos h
  grw [le_div_iff₀' (by positivity), ← m h, b g h l l' e |>.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)), mul_pow, pow_mul, mul_assoc]

theorem exists_compact (c : IsCompact C) (m r R) :
    ∃ C' : Set (GA n E), IsCompact C' ∧ ∀ g, Lies m C r g → height g ≤ R → ∃ γ ∈ pinned n E m, global γ * g ∈ C' := by
  classical
  obtain ⟨D, cd, h⟩ := mahler E n r R
  obtain ⟨ρ, -, d⟩ := exists_domain_subset E
  obtain ⟨K, ck, v⟩ := exists_vecMul (isCompact_univ_pi fun _ => ((isCompact_cube (r := ρ)).insert 0).insert 1) c
  obtain ⟨K', c', v'⟩ := exists_vecMul ck cd.inv
  let P (η : Fin n → Fin n → E) (δ : GL (Fin n) E) := ∀ i : Fin n, m ≤ i → δ.1 i = η i
  refine ⟨_, ((Set.Finite.pi fun _ => (finite_rat c').insert 0).image fun η => global (Classical.epsilon (P η))).isCompact.mul cd, fun g l b => ?_⟩
  obtain ⟨δ, x, mx, e⟩ := h g l.det b
  obtain ⟨u, p, c, mc, e'⟩ := l.mem
  have (i : Fin n) := exists_round (pinned_mono (le_max_left m (i + 1)) p) (Pi.single i 1)
  choose η a o using this
  let y := upper fun p : Above n => η p.1.1 p.1.2
  have row (i) : y.1 i = η i := funext fun j => by have := a i j; simp only [y, upper_apply, Pi.single_apply] at this ⊢; grind
  let ζ (i : Fin n) := if m ≤ i then η i ᵥ* δ.1 else 0
  have q : P ζ (y * δ) := fun i l => by simp only [ζ, l, ite_true, ← row]; rfl
  have q' := Classical.epsilon_spec ⟨_, q⟩
  refine ⟨Classical.epsilon (P ζ) * (y * δ)⁻¹ * y, mul_mem (fun i l j _ => ?_) (upper_mem_pinned _), _, ⟨ζ, fun i _ => ?_, rfl⟩, x, mx, by simp [e, mul_assoc]⟩
  · rw [Units.val_mul, mul_apply, q' i l, ← q i l, ← mul_apply, Units.mul_inv, one_apply]
  by_cases l : m ≤ i
  swap; · exact .inl (ite_eq_right l)
  have := v' _ (v (rat (η i) ᵥ* u.1) (fun j _ => ?_) c mc) _ (Set.inv_mem_inv.2 mx)
  · rw [vecMul_vecMul, vecMul_vecMul, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← e', e, mul_inv_cancel_right, vecMul_global] at this
    exact .inr (by simpa only [ζ, l, ite_true])
  obtain s | s := le_or_gt j i
  · rw [vecMul_congr (pinned_mono (le_max_left m (i + 1)) p) (v := rat (η i)) (w := rat (Pi.single i 1)) (j := j) (fun x l => congrArg (algebraMap E _) (a i x l)) (by omega),
      rat_single_vecMul, p i l j s]
    split_ifs <;> simp
  · exact .inr (.inr (d (o i j (by omega))))

end FormsAsCovers.Boundary.Whittaker
