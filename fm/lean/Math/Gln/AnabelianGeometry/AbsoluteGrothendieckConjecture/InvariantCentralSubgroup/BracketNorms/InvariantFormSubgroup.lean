import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section

section
variable {G A : Type} [Group G] [AddCommGroup A] {K : Subgroup G} {f : G → A}

theorem map_one_eq_zero_of_additiveOn_subgroup (h : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x + f y) : f 1 = 0 := by
  have h1 := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h1
  exact left_eq_add.1 h1

theorem map_inv_eq_neg_of_additiveOn_subgroup (h : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x + f y) {x : G} (hx : x ∈ K) :
    f x⁻¹ = -f x := by
  have h1 := h x hx x⁻¹ (inv_mem hx)
  rw [mul_inv_cancel, map_one_eq_zero_of_additiveOn_subgroup h] at h1
  exact eq_neg_of_add_eq_zero_right h1.symm

theorem map_pow_eq_nsmul_of_additiveOn_subgroup (h : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x + f y) {x : G} (hx : x ∈ K) (n : ℕ) :
    f (x ^ n) = n • f x := by
  induction n with
  | zero => rw [pow_zero, map_one_eq_zero_of_additiveOn_subgroup h, zero_smul]
  | succ n ih => rw [pow_succ, h _ (pow_mem hx n) _ hx, ih, succ_nsmul]
end

variable (l : ℕ) [Fact l.Prime]

theorem exists_central_subgroup_of_invariant_form {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Φ : Type}
    [Group Φ] (act : Φ →* MulAut G) {ι : Type} [Nonempty ι] (B : ι → Subgroup G)
    (U K V : Subgroup G) (f : G → ZMod l) (hKn : K.Normal) (hVn : V.Normal) (hKU : K ≤ U)
    (hVU : V ≤ U) (hVo : IsOpen (V : Set G))
    (hadd : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x + f y)
    (hconj : ∀ g ∈ K, ∀ x : G, f (x * g * x⁻¹) = f g)
    (hK : ∀ π : Φ, ∀ g ∈ K, act π g ∈ K) (hact : ∀ π : Φ, ∀ g ∈ K, f (act π g) = f g)
    (hV : ∀ π : Φ, ∀ x ∈ V, act π x ∈ V) (hVK : ∀ x ∈ V, x ∈ K → f x = 0)
    (hB : ∀ i : ι, ∃ b ∈ B i, b ∈ K ∧ f b ≠ 0) : ∃ M C : Subgroup G, Cen l act B U M C := by
  let M0 : Subgroup G :=
    { carrier := {x : G | x ∈ K ∧ f x = 0}
      one_mem' := ⟨one_mem _, map_one_eq_zero_of_additiveOn_subgroup hadd⟩
      mul_mem' := fun {x y : G} hx hy =>
        ⟨mul_mem hx.1 hy.1, by rw [hadd x hx.1 y hy.1, hx.2, hy.2, add_zero]⟩
      inv_mem' := fun {x : G} hx => ⟨inv_mem hx.1, by rw [map_inv_eq_neg_of_additiveOn_subgroup hadd hx.1, hx.2, neg_zero]⟩ }
  have hM0 : ∀ x : G, x ∈ M0 ↔ x ∈ K ∧ f x = 0 := fun _ => Iff.rfl
  have hM0n : M0.Normal :=
    ⟨fun x hx g => ⟨hKn.conj_mem x hx.1 g, by rw [hconj x hx.1 g]; exact hx.2⟩⟩
  have hMn : (V ⊔ M0).Normal := Subgroup.sup_normal V M0
  have hin : ∀ x ∈ K, ∀ y ∈ K, f x = f y → x * y⁻¹ ∈ V ⊔ M0 := fun x hx y hy h =>
    Subgroup.mem_sup_right ((hM0 _).2 ⟨mul_mem hx (inv_mem hy), by
      rw [hadd x hx _ (inv_mem hy), map_inv_eq_neg_of_additiveOn_subgroup hadd hy, h, add_neg_cancel]⟩)
  have hExteriorTensorAction : ∀ π : Φ, ∀ x ∈ V ⊔ M0, act π x ∈ V ⊔ M0 := by
    intro π x hx
    obtain ⟨v, hv, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hx
    rw [map_mul]
    exact mul_mem (Subgroup.mem_sup_left (hV π v hv))
      (Subgroup.mem_sup_right ((hM0 _).2 ⟨hK π y hy.1, by rw [hact π y hy.1]; exact hy.2⟩))
  have hsur : ∀ b ∈ K, f b ≠ 0 → ∀ z : ZMod l, ∃ n : ℕ, f (b ^ n) = z := by
    intro b hb h0 z
    refine ⟨(z * (f b)⁻¹).val, ?_⟩
    rw [map_pow_eq_nsmul_of_additiveOn_subgroup hadd hb, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ h0,
      mul_one]
  refine ⟨V ⊔ M0, (V ⊔ M0) ⊔ K, Subgroup.isOpen_mono le_sup_left hVo, hMn, le_sup_left,
    sup_le (sup_le hVU fun x hx => hKU hx.1) hKU, ?_, ?_, hExteriorTensorAction, ?_, ?_⟩
  · let F : K →* Multiplicative (ZMod l) :=
      MonoidHom.mk' (fun g => Multiplicative.ofAdd (f g)) fun x y => by
        rw [← ofAdd_add, ← hadd x x.2 y y.2]; rfl
    have hk : (V ⊔ M0).subgroupOf K = F.ker := by
      ext x
      rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
      change _ ↔ f x = 0
      constructor
      · intro hx
        obtain ⟨v, hv, y, hy, hxy⟩ := Subgroup.mem_sup_of_normal_left.1 hx
        have hvK : v ∈ K := by
          rw [← eq_mul_inv_iff_mul_eq] at hxy
          rw [hxy]
          exact mul_mem x.2 (inv_mem hy.1)
        rw [← hxy, hadd v hvK y hy.1, hVK v hv hvK, hy.2, add_zero]
      · intro hx
        exact Subgroup.mem_sup_right ((hM0 _).2 ⟨x.2, hx⟩)
    have hr : F.range = ⊤ := by
      rw [MonoidHom.range_eq_top]
      intro z
      obtain ⟨b, _, hb, h0⟩ := hB (Classical.arbitrary ι)
      obtain ⟨n, hn⟩ := hsur b hb h0 (Multiplicative.toAdd z)
      exact ⟨⟨b ^ n, pow_mem hb n⟩, congrArg Multiplicative.ofAdd hn⟩
    rw [Subgroup.relIndex_sup_left, Subgroup.relIndex, hk, Subgroup.index_ker, hr,
      Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · intro c hc g
    obtain ⟨m, hm, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hc
    have h1 := mul_mem (mul_mem (hMn.conj_mem m hm g)
      (hin _ (hKn.conj_mem k hk g) k hk (hconj k hk g))) (inv_mem hm)
    convert h1 using 1
    group
  · intro π c hc
    obtain ⟨m, hm, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hc
    have h1 := mul_mem (mul_mem (hExteriorTensorAction π m hm)
      (hin _ (hK π k hk) k hk (hact π k hk))) (inv_mem hm)
    convert h1 using 1
    rw [map_mul]
    group
  · intro i g c hc
    obtain ⟨m, hm, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hc
    obtain ⟨b, hbB, hb, h0⟩ := hB i
    obtain ⟨n, hn⟩ := hsur b hb h0 (f k)
    refine ⟨b ^ n, pow_mem hbB n, ?_⟩
    have h1 := hMn.conj_mem _ (mul_mem (inv_mem hm)
      (hin _ (hKn.conj_mem _ (pow_mem hb n) g) k hk
        (by rw [hconj _ (pow_mem hb n) g, hn]))) k⁻¹
    convert h1 using 1
    group

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
