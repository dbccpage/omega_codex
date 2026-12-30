import Mathlib
noncomputable section
open Filter Topology
namespace ArtinSoluble.X.D9.PrincipalCongruenceSubgroup₄
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {B J K : Subgroup G} (ψ : B →* ℂ) {f φ : G → ℂ}

def R : Representation ℂ G (G → ℂ) := ⟨⟨fun k => LinearMap.funLeft ℂ ℂ (· * k), by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]⟩
@[simp] theorem R_apply (k g : G) : R k f g = f (g * k) := rfl

def series : Submodule ℂ (G → ℂ) where
  carrier := {f | IsLocallyConstant (R · f) ∧ ∀ (b : B) g, f (b * g) = ψ b * f g}
  zero_mem' := ⟨.const 0, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, by simp [a.2, b.2, mul_add, -Subtype.forall]⟩
  smul_mem' c _ a := ⟨a.1.comp (c • ·), by simp [a.2, mul_left_comm, -Subtype.forall]⟩

variable (J) in
def Contracts : Prop := ∀ O ∈ 𝓝 (1 : G), ∃ t : B, ∀ j ∈ J, ∃ b : B, ψ b = 1 ∧ t.1 * (b.1 * j) * t.1⁻¹ ∈ O

variable {ψ}

theorem smooth (h : ∀ᶠ k in 𝓝 1, ∀ g, f (g * k) = f g) : IsLocallyConstant (R · f) := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
  rw [← map_mul_left_nhds_one, eventually_map]; exact h.mono fun k h => funext fun g => by simp [← mul_assoc, h]

theorem R_mem (k) (h : f ∈ series ψ) : R k f ∈ series ψ :=
  ⟨by simpa [Function.comp_def] using h.1.comp_continuous (continuous_mul_const k), fun b g => by simp [mul_assoc, h.2]⟩

theorem exists_orbit (c : IsCompact (K : Set G)) (h : f ∈ series ψ) :
    ∃ s : Finset (G → ℂ), f ∈ s ∧ (∀ u ∈ s, ∃ k ∈ K, R k f = u) ∧ ∀ k ∈ K, R k (∑ u ∈ s, u) = ∑ u ∈ s, u := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 c
  obtain ⟨s, e⟩ := (h.1.comp_continuous (f := (Subtype.val : K → G)) continuous_subtype_val).range_finite.exists_finset
  have m : ∀ k ∈ K, ∀ u ∈ s, R k u ∈ s := by simp only [e]; rintro k m _ ⟨l, rfl⟩; exact ⟨⟨k, m⟩ * l, by simp⟩
  exact ⟨s, (e _).2 ⟨1, by simp⟩, by simp [e], fun k h => (map_sum ..).trans
    (Finset.sum_nbij' (R k) (R k⁻¹) (m k h) (m _ (inv_mem h)) (by simp) (by simp) fun _ _ => rfl)⟩

theorem exists_cell (o : IsOpen (J : Set G)) (h : ∀ b : B, b.1 ∈ J → ψ b = 1) :
    ∃ φ ∈ series ψ, φ 1 = 1 ∧ (∀ j ∈ J, ∀ g, φ (g * j) = φ g) ∧ ∀ g, φ g ≠ 0 → ∃ x : B × J, x.1.1 * x.2.1 = g := by
  classical
  let m (x : B × J) := x.1.1 * x.2.1
  let f := m.extend (ψ ·.1) 0
  have val : ∀ x, f (m x) = ψ x.1 := Function.FactorsThrough.extend_apply (fun ⟨a, i⟩ ⟨b, j⟩ q => by
    obtain ⟨a, rfl⟩ := mul_left_surjective b a
    simp [h a ((J.mul_mem_cancel_right i.2).1 ((by simpa [m, mul_assoc] using q : a.1 * i = j) ▸ j.2))]) _
  have zero : ∀ {g}, (¬ ∃ x, m x = g) → f g = 0 := Function.extend_apply' _ _ _
  have eqv (b : B) (j : J) (g) : f (b.1 * g * j) = ψ b * f g := by
    obtain ⟨x, rfl⟩ | k := em (∃ x, m x = g)
    · rw [val, ← map_mul, ← val (b * x.1, x.2 * j)]; simp [m, mul_assoc]
    · rw [zero k, mul_zero]
      exact zero fun ⟨x, q⟩ => k ⟨(b⁻¹ * x.1, x.2 * j⁻¹), by simpa [m, mul_assoc] using congrArg (b.1⁻¹ * · * j.1⁻¹) q⟩
  have fix (j) (k : j ∈ J) (g) : f (g * j) = f g := by simpa using eqv 1 ⟨j, k⟩ g
  exact ⟨f, ⟨smooth (mem_of_superset (o.mem_nhds J.one_mem) fix), fun b g => by simpa using eqv b 1 g⟩, by simpa [m] using val 1, fix,
    fun _ => not_imp_comm.1 zero⟩

theorem exists_generator {X : Set G} (cX : IsCompact X) (iw : ∀ g : G, ∃ b : B, ∃ x ∈ X, g = b * x) (o : IsOpen (J : Set G)) (c : IsCompact (J : Set G))
    (h : ∀ b : B, b.1 ∈ J → ψ b = 1) (con : Contracts J ψ) : ∃ φ ∈ series ψ, φ ≠ 0 ∧ (∀ j ∈ J, R j φ = φ) ∧
      ∀ M ≤ series ψ, (∀ g, R g φ ∈ M) → series ψ ≤ M := by
  classical
  obtain ⟨φ, hφ, one, fix, supp⟩ := exists_cell o h
  refine ⟨φ, hφ, fun z => by simp [z] at one, fun j h => funext (fix j h), fun M le mem f hf => ?_⟩
  obtain ⟨K, o, c, hK⟩ : ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ ∀ k ∈ K, R k f = f := by
    let S : Subgroup G := ⟨⟨⟨{k | R k f = f}, by simp +contextual⟩, by simp⟩, fun {k} h => by simpa using (congrArg (R k⁻¹) h).symm⟩
    have o : IsOpen (↑(J ⊓ S) : Set G) := o.inter (hf.1.isOpen_fiber f)
    exact ⟨_, o, c.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ o) fun _ h => h.1, fun _ h => h.2⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset G, ∀ g, f g ≠ 0 → ∃ x ∈ s, ∃ b : B, ∃ k ∈ K, g = b * (x * k) := by
    obtain ⟨s, h⟩ := cX.elim_finite_subcover (fun x : G => (x⁻¹ * ·) ⁻¹' K) (fun _ => o.preimage (by fun_prop)) fun x _ => Set.mem_iUnion.2 ⟨x, by simp⟩
    refine ⟨s, fun g _ => ?_⟩
    obtain ⟨b, y, m, rfl⟩ := iw g
    obtain ⟨x, m, k⟩ := Set.mem_iUnion₂.1 (h m)
    exact ⟨x, m, b, _, k, by simp⟩
  induction s using Finset.induction_on generalizing f with
  | empty => rw [show f = 0 from funext (by simpa using hs)]; exact M.zero_mem
  | insert x s _ ih =>
  have cell : ∀ {f}, f ∈ series ψ → ∀ {k}, R k f = f → ∀ b : B, f (b * (x * k)) = ψ b * f x := fun h _ e b => by rw [h.2, ← congrFun e x]; rfl
  suffices ∃ F ∈ M, (∀ k ∈ K, R k F = F) ∧ (F x = 0 → f x = 0) ∧ ∀ g, F g ≠ 0 → ∃ b : B, ∃ k ∈ K, g = b * (x * k) by
    obtain ⟨F, m, fx, ne, su⟩ := this
    have m' := M.smul_mem (f x / F x) m
    refine (M.sub_mem_iff_left m').1 (ih _ (sub_mem hf (le m')) (fun k h => by simp [hK k h, fx k h]) fun g z => ?_)
    have no : ¬ ∃ b : B, ∃ k ∈ K, g = b * (x * k) := by
      rintro ⟨b, k, h, rfl⟩
      simp [cell hf (hK k h), cell (le m) (fx k h), mul_left_comm _ (ψ b), div_mul_cancel_of_imp ne] at z
    exact ((Finset.exists_mem_insert ..).1 (hs g (by simpa [not_imp_comm.1 (su g) no] using z))).resolve_left no
  obtain ⟨t, ht⟩ := con ((x⁻¹ * · * x) ⁻¹' K) ((o.preimage (by fun_prop)).mem_nhds (by simp))
  obtain ⟨S, self, orb, fx⟩ := exists_orbit c (R_mem (x⁻¹ * t) hφ)
  have key : ∀ u ∈ S, ∀ g, u g ≠ 0 → f x * u g = ψ t * f g ∧ ∃ b : B, ∃ k ∈ K, g = b * (x * k) := fun u m g ne => by
    obtain ⟨k, hk, rfl⟩ := orb u m
    simp only [R_apply] at ne ⊢
    obtain ⟨⟨a, j, hj⟩, e⟩ := supp _ ne
    obtain ⟨b, b1, m⟩ := ht j hj
    have m := K.mul_mem m (inv_mem hk)
    have eg : g = (a * b⁻¹ * t⁻¹).1 * (x * (x⁻¹ * (t.1 * (b.1 * j) * t.1⁻¹) * x * k⁻¹)) := by
      obtain rfl : j = a.1⁻¹ * _ := eq_inv_mul_of_mul_eq e
      simp [mul_assoc]
    refine ⟨?_, _, _, m, eg⟩
    rw [← e, hφ.2, show φ j = 1 by simpa [one] using fix j hj 1, eg, cell hf (hK _ m), ← mul_assoc (ψ t), mul_comm (ψ t), ← map_mul,
      inv_mul_cancel_right, map_mul, show ψ b⁻¹ = 1 from ψ.ker.inv_mem b1, mul_comm]
  refine ⟨_, M.sum_mem fun u m => ?_, fx, fun z => ?_, fun g ne => ?_⟩
  · obtain ⟨k, -, rfl⟩ := orb u m; simpa using mem (k * (x⁻¹ * t))
  · have z := mul_eq_zero_of_right (f x) z
    have t0 := ((Group.isUnit t).map ψ).ne_zero
    rw [Finset.sum_apply, ← Finset.sum_filter_ne_zero, Finset.mul_sum, Finset.sum_eq_card_nsmul
      fun u m => (key u (Finset.mem_filter.1 m).1 x (Finset.mem_filter.1 m).2).1, smul_eq_zero] at z
    exact (mul_eq_zero_iff_left t0).1 (z.resolve_left (Finset.card_ne_zero_of_mem (Finset.mem_filter.2
      ⟨self, ne_of_eq_of_ne (by simpa [one] using hφ.2 t 1) t0⟩)))
  rw [Finset.sum_apply] at ne
  obtain ⟨u, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact (key u m g ne).2

theorem exists_quotient {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) {v : V} (ne : v ≠ 0)
    (gen : ∀ M : Submodule ℂ V, (∀ g, ρ g v ∈ M) → ∀ w, w ∈ M) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (π : Representation ℂ G W) (T : V →ₗ[ℂ] W),
      π.IsIrreducible ∧ Function.Surjective T ∧ ∀ g w, T (ρ g w) = π g (T w) := by
  obtain ⟨M, -, h⟩ := zorn_le_nonempty₀ {M : Submodule ℂ V | v ∉ M ∧ ∀ g, M ≤ M.comap (ρ g)} (fun c sub ch y hy => ⟨sSup c,
    ⟨fun h => let ⟨_, a, b⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ ch.directedOn).1 h; (sub a).1 b,
      fun g => sSup_le fun _ m => ((sub m).2 g).trans (Submodule.comap_mono (le_sSup m))⟩, fun _ => le_sSup⟩) ⊥ ⟨ne, fun _ => bot_le⟩
  have : Nontrivial (Subrepresentation (ρ.quotient M h.1.2)) := ⟨⊥, ⊤, fun e => h.1.1 ((Submodule.Quotient.mk_eq_zero M).1 (e.ge trivial))⟩
  refine ⟨_, _, _, ρ.quotient M h.1.2, M.mkQ, ⟨fun S => ?_⟩, M.mkQ_surjective, fun _ _ => rfl⟩
  let N := S.toSubmodule.comap M.mkQ
  have st : ∀ g, N ≤ N.comap (ρ g) := fun g _ m => S.apply_mem_toSubmodule g m
  refine (em' (v ∈ N)).imp (fun m => bot_unique ?_) fun m => top_unique ?_ <;> rintro ⟨w⟩ k
  · exact (Submodule.Quotient.mk_eq_zero M).2 (h.2 ⟨m, st⟩ (M.le_comap_mkQ _) k)
  · exact gen N (st · m) w

end ArtinSoluble.X.D9.PrincipalCongruenceSubgroup₄
