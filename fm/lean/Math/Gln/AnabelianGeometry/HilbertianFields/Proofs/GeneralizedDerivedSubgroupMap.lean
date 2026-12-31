import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
namespace AbelianSimpleImage
variable {G H : Type} [Group G] [Group H] {B U : Subgroup G}

theorem commutatorElement_mem_commutator_self {a b : G} (ha : a ∈ B) (hb : b ∈ B) : a * b * a⁻¹ * b⁻¹ ∈ ⁅B, B⁆ := by
  have := Subgroup.commutator_mem_commutator ha hb
  rwa [commutatorElement_def] at this

theorem commutator_self_le_of_forall_mem (h : ∀ a ∈ B, ∀ b ∈ B, a * b * a⁻¹ * b⁻¹ ∈ U) : ⁅B, B⁆ ≤ U :=
  Subgroup.commutator_le.2 fun a ha b hb => by rw [commutatorElement_def]; exact h a ha b hb

theorem isAbelianSimpleQuotient_commutator (B : Subgroup G) : IsAbelianSimpleQuotient B ⁅B, B⁆ := by
  have le : ⁅B, B⁆ ≤ B := commutator_self_le_of_forall_mem fun a ha b hb => mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  refine ⟨le, fun b hb u hu => ?_, Or.inl le_rfl⟩
  have := mul_mem (commutatorElement_mem_commutator_self hb (le hu)) hu
  rwa [inv_mul_cancel_right] at this

theorem isAbelianSimpleQuotient_map (φ : G →* H) (h : IsAbelianSimpleQuotient B U) : IsAbelianSimpleQuotient (B.map φ) (U.map φ) := by
  refine ⟨Subgroup.map_mono h.1, ?_, h.2.2.imp (fun c => ?_) fun s W l1 l2 n => ?_⟩
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨u, hu, rfl⟩
    exact ⟨_, h.2.1 b hb u hu, by rw [map_mul, map_mul, map_inv]⟩
  · rw [← Subgroup.map_commutator]
    exact Subgroup.map_mono c
  · have e : (B ⊓ W.comap φ).map φ = W := le_antisymm (by
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := l2 hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    refine (s (B ⊓ W.comap φ) (le_inf h.1 fun u hu => l1 ⟨u, hu, rfl⟩) inf_le_left fun b hb u hu =>
      ⟨B.mul_mem (B.mul_mem hb hu.1) (B.inv_mem hb), ?_⟩).imp (fun q => by rw [← e, q]) fun q => by rw [← e, q]
    show φ (b * u * b⁻¹) ∈ W
    rw [map_mul, map_mul, map_inv]
    exact n _ ⟨b, hb, rfl⟩ _ hu.2

theorem mem_of_central_mod_simple_quotient (h : IsAbelianSimpleQuotient B U) (n : ¬ ⁅B, B⁆ ≤ U) {k : G} (hk : k ∈ B) (c : ∀ x ∈ B, k * x * k⁻¹ * x⁻¹ ∈ U) : k ∈ U := by
  let Z : Subgroup G :=
    { carrier := {b | b ∈ B ∧ ∀ x ∈ B, b * x * b⁻¹ * x⁻¹ ∈ U}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun x hx => by
        rw [show a * b * x * (a * b)⁻¹ * x⁻¹ = a * (b * x * b⁻¹ * x⁻¹) * a⁻¹ * (a * x * a⁻¹ * x⁻¹) by group]
        exact mul_mem (h.2.1 a ha.1 _ (hb.2 x hx)) (ha.2 x hx)⟩
      one_mem' := ⟨one_mem _, fun x _ => by
        rw [show 1 * x * 1⁻¹ * x⁻¹ = 1 by group]
        exact one_mem _⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun x hx => by
        rw [show a⁻¹ * x * a⁻¹⁻¹ * x⁻¹ = a⁻¹ * (a * x * a⁻¹ * x⁻¹)⁻¹ * a⁻¹⁻¹ by group]
        exact h.2.1 _ (inv_mem ha.1) _ (inv_mem (ha.2 x hx))⟩ }
  rcases (h.2.2.resolve_left n) Z (fun u hu => ⟨h.1 hu, fun x hx => by
      rw [show u * x * u⁻¹ * x⁻¹ = u * (x * u⁻¹ * x⁻¹) by group]
      exact mul_mem hu (h.2.1 x hx _ (inv_mem hu))⟩) (fun _ hz => hz.1) (fun g hg z hz =>
      ⟨mul_mem (mul_mem hg hz.1) (inv_mem hg), fun x hx => by
        rw [show g * z * g⁻¹ * x * (g * z * g⁻¹)⁻¹ * x⁻¹ = g * (z * (g⁻¹ * x * g) * z⁻¹ * (g⁻¹ * x * g)⁻¹) * g⁻¹ by group]
        exact h.2.1 g hg _ (hz.2 _ (mul_mem (mul_mem (inv_mem hg) hx) hg))⟩) with e | e
  · exact e.le ⟨hk, c⟩
  · exact (n (commutator_self_le_of_forall_mem fun a ha => (e.ge ha).2)).elim
end AbelianSimpleImage
open AbelianSimpleImage

theorem generalizedDerivedSubgroupMap_of_simultaneousLift (qq : HilbertianFields.SimultaneousLiftSimpleQuotients) : HilbertianFields.GeneralizedDerivedSubgroupMap := by
  intro G H _ _ _ φ B h hh
  have m : ∀ U, IsAbelianSimpleQuotient B U → h ∈ U.map φ := fun U n => Subgroup.mem_sInf.1 hh _ (isAbelianSimpleQuotient_map φ n)
  have nc := isAbelianSimpleQuotient_commutator B
  obtain ⟨c, hc, rfl⟩ := m _ nc
  obtain ⟨w, hw, q⟩ := qq G B (φ.ker ⊓ ⁅B, B⁆) {U | IsAbelianSimpleQuotient B U} c (Set.toFinite _) (fun _ n => n) (inf_le_right.trans nc.1)
    (fun b hb u hu => ⟨(MonoidHom.normal_ker φ).conj_mem u hu.1 b, nc.2.1 b hb u hu.2⟩) (nc.1 hc)
  refine ⟨c * w, Subgroup.mem_sInf.2 fun U n => ?_, by rw [map_mul, MonoidHom.mem_ker.1 hw.1, mul_one]⟩
  by_cases l : ⁅B, B⁆ ≤ U
  · exact l (mul_mem hc hw.2)
  rcases (q U n).resolve_left l with r | r
  · obtain ⟨u, hu, e⟩ := m U n
    have kB : u⁻¹ * c ∈ B := mul_mem (inv_mem (n.1 hu)) (nc.1 hc)
    have k1 : φ (u⁻¹ * c) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
    have := mul_mem hu (mem_of_central_mod_simple_quotient n l kB fun x hx => r ⟨MonoidHom.mem_ker.2 (by
      rw [map_mul, map_mul, map_mul φ (u⁻¹ * c), map_inv φ (u⁻¹ * c), k1, map_inv]
      group), commutatorElement_mem_commutator_self kB hx⟩)
    rw [mul_inv_cancel_left] at this
    exact mul_mem this (r hw)
  · exact r
end HilbertianFields.HilbertianProofs
