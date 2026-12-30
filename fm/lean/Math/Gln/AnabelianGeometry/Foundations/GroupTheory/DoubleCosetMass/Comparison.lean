import Gln.AnabelianGeometry.Foundations.GroupTheory.DoubleCosetMass.CharacterVanishing
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.DoubleCosetMass
variable {G : Type} [Group G] {Om : Type} [Field Om]

theorem mass_eq_zero_of_nontrivial_characters [CharZero Om] (m0 : M0) (lv : MassLevelChange) (ob : MassOrbitDecomposition) (Γ U J A : Subgroup G) (hΓ : Γ ≤ A) (hUA : U ≤ A)
    (hn : ∀ n ∈ U, ∀ γ ∈ Γ, γ * n * γ⁻¹ ∈ U)
    (h1 : ∀ g ∈ A, Finite (DoubleCosetQuotient₃ (Γ.subgroupOf U) ((J.map (MulAut.conj g).toMonoidHom).subgroupOf U)))
    (h2 : ∀ g ∈ A, Finite (DoubleCosetStabilizer Γ J g)) (h3 : ∀ g ∈ A, (MulAut.conj g • J).relIndex J ≠ 0)
    (f : G → Om) (hf : HasFiniteDoubleCosetSupport Γ J f) (hA : ∀ g, g ∉ A → f g = 0) {ι : Type} (χ : ι → G → Om)
    (h4 : ∀ g ∈ A, ∃ (s : Finset ι) (c : ι → Om), (∀ i ∈ s, (∀ u ∈ U, ∀ v ∈ U, χ i (u * v) = χ i u * χ i v) ∧ ∃ x ∈ U, χ i x ≠ 1) ∧
      ∀ u ∈ U, f (u * g) = ∑ i ∈ s, c i * χ i u) : ms Γ J f = 0 := by
  let H : Subgroup G :=
    { carrier := {g | ∃ γ ∈ Γ, ∃ u ∈ U, g = γ * u}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, u, hu, rfl⟩ ⟨b, hb, v, hv, rfl⟩
        exact ⟨a * b, mul_mem ha hb, _, mul_mem (hn u hu _ (inv_mem hb)) hv, by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, u, hu, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, _, hn _ (inv_mem hu) _ ha, by group⟩ }
  have hΓH : Γ ≤ H := fun a ha => ⟨a, ha, 1, one_mem _, by simp⟩
  have hUH : U ≤ H := fun a ha => ⟨1, one_mem _, a, ha, by simp⟩
  have hHA : H ≤ A := by
    rintro _ ⟨a, ha, u, hu, rfl⟩
    exact mul_mem (hΓ ha) (hUA hu)
  rw [ob G Om Γ J H hΓH f hf]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  generalize Quot.out d = g
  by_cases hg : g ∈ A
  swap
  · have : (fun n : H => f (n * g)) = 0 := funext fun n => hA _ fun h => hg ((mul_mem_cancel_left (hHA n.2)).1 h)
    rw [this]; simp [ms]
  obtain ⟨s, c, hs, hc⟩ := h4 g hg
  have mem : ∀ x y : G, y ∈ MulAut.conj x • J ↔ x⁻¹ * y * x ∈ J := fun x y => by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; simp
  refine mass_eq_zero_of_sum_characters m0 lv (Γ.subgroupOf H) (U.subgroupOf H) ?_ (fun i n => χ i n) s ?_ _ _ c ⟨fun _ _ _ _ _ => rfl, ?_, ?_⟩ ?_ ?_ ?_
  · rintro ⟨_, a, ha, u, hu, rfl⟩
    exact ⟨⟨a, hΓH ha⟩, ha, ⟨u, hUH hu⟩, hu, rfl⟩
  · intro i hi
    obtain ⟨p, x, hx, q⟩ := hs i hi
    exact ⟨fun u hu v hv => p _ hu _ hv, ⟨x, hUH hx⟩, hx, q⟩
  · have := h1 g hg
    have : Finite (DoubleCosetQuotient₃ (Γ.subgroupOf H) ((MulAut.conj g • J).subgroupOf H)) := by
      refine Finite.of_surjective (fun d : DoubleCosetQuotient₃ (Γ.subgroupOf U) ((J.map (MulAut.conj g).toMonoidHom).subgroupOf U) =>
        Quot.mk _ ⟨(Quot.out d).1, hUH (Quot.out d).2⟩) ?_
      rintro ⟨_, a, ha, u, hu, rfl⟩
      obtain ⟨b, hb, h, hh, e⟩ := exists_doubleCoset_out_eq_mul_mul (Γ.subgroupOf U) ((J.map (MulAut.conj g).toMonoidHom).subgroupOf U) ⟨u, hu⟩
      refine ⟨Quot.mk _ ⟨u, hu⟩, (Quot.sound ⟨⟨b * a⁻¹, hΓH (mul_mem hb (inv_mem ha))⟩, Γ.mul_mem hb (inv_mem ha), ⟨h, hUH h.2⟩, hh, ?_⟩).symm⟩
      apply Subtype.ext
      simp only [e, Subgroup.coe_mul]; group
    exact Set.toFinite _
  · intro n _
    have := h2 (n * g) (mul_mem (hHA n.2) hg)
    refine Finite.of_injective (β := DoubleCosetStabilizer Γ J (n * g)) (fun a => ⟨⟨a.1.1.1, a.1.2⟩, ?_⟩) ?_
    · have := (mem _ _).1 (Subgroup.mem_subgroupOf.1 a.2)
      simpa [mul_assoc] using this
    · intro a b h
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x => x.1.1) h)))
  · intro x
    have e : MulAut.conj x • (MulAut.conj g • J).subgroupOf H = (MulAut.conj (x * g) • J).subgroupOf H := by
      ext y
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, mem, mem]
      simp [mul_assoc]
    rw [e]
    apply Subgroup.relIndex_comap_ne_zero
    have := h3 (g⁻¹ * x * g) (mul_mem (mul_mem (inv_mem hg) (hHA x.2)) hg)
    rwa [← Subgroup.relIndex_pointwise_smul (MulAut.conj g), smul_smul, ← map_mul, show g * (g⁻¹ * x * g) = x * g by group] at this
  · intro n a ha h hh
    have := hf.1 (n * g) a ha _ ((mem _ _).1 (Subgroup.mem_subgroupOf.1 hh))
    show f _ = f _
    rw [← this]; congr 1; simp [mul_assoc]
  · exact fun u hu => hc _ hu

theorem mass_eq_of_mass_mul_eq [CharZero Om] (m0 : M0) (Γ H J A : Subgroup G) (hΓ : Γ ≤ H) (hHA : H ≤ A) (hJ : J ≤ A)
    (h1 : ∀ g ∈ A, Finite (DoubleCosetQuotient₃ (Γ.subgroupOf H) ((J.map (MulAut.conj g).toMonoidHom).subgroupOf H)))
    (h2 : ∀ g ∈ A, Finite (DoubleCosetStabilizer Γ J g)) (f f' : G → Om) (hf : HasFiniteDoubleCosetSupport Γ J f) (hf' : IsBiInvariant₂ H J f')
    (hA : ∀ g, g ∉ A → f g = 0) (hA' : ∀ g, g ∉ A → f' g = 0)
    (h : ∀ e : G → Om, HasFiniteDoubleCosetSupport Γ J e → IsBiInvariant₂ H J e → ms Γ J (e * f) = ms Γ J (e * f')) : HasFiniteDoubleCosetSupport Γ J f' ∧ ms Γ J f = ms Γ J f' := by
  have fin : ∀ g ∈ A, {c : DoubleCosetQuotient₃ Γ J | ∃ n ∈ H, ∃ h ∈ J, Quot.out c = n * g * h}.Finite := by
    intro g hg
    have := h1 g hg
    refine (Set.finite_range fun d : DoubleCosetQuotient₃ (Γ.subgroupOf H) ((J.map (MulAut.conj g).toMonoidHom).subgroupOf H) =>
        (Quot.mk _ ((Quot.out d).1 * g) : DoubleCosetQuotient₃ Γ J)).subset ?_
    rintro c ⟨n, hn, y, hy, e⟩
    obtain ⟨b, hb, z, ⟨w, hw, hz⟩, e'⟩ := exists_doubleCoset_out_eq_mul_mul (Γ.subgroupOf H) ((J.map (MulAut.conj g).toMonoidHom).subgroupOf H) ⟨n, hn⟩
    refine ⟨Quot.mk _ ⟨n, hn⟩, ?_⟩
    rw [← Quot.out_eq c]
    refine (Quot.sound ⟨b, hb, y⁻¹ * w, mul_mem (inv_mem hy) hw, ?_⟩).symm
    have : (z : G) = g * w * g⁻¹ := hz.symm
    simp only [e, e', Subgroup.coe_mul, this]; group
  have ind : ∀ T : Set G, T.Finite → T ⊆ A → ∃ e : G → Om, HasFiniteDoubleCosetSupport Γ J e ∧ IsBiInvariant₂ H J e ∧ (∀ g ∈ T, e g = 1) ∧
      ∀ x, e x = 0 ∨ e x = 1 ∧ ∃ g ∈ T, ∃ n ∈ H, ∃ h ∈ J, x = n * g * h := by
    intro T hT hTA
    have iv : IsBiInvariant₂ H J fun x => if ∃ g ∈ T, ∃ n ∈ H, ∃ h ∈ J, x = n * g * h then (1 : Om) else 0 := by
      intro x a ha b hb
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨g, hg, n, hn, y, hy, e⟩
        exact ⟨g, hg, a⁻¹ * n, mul_mem (inv_mem ha) hn, y * b⁻¹, mul_mem hy (inv_mem hb), by
          rw [show x = a⁻¹ * (a * x * b) * b⁻¹ by group, e]; group⟩
      · rintro ⟨g, hg, n, hn, y, hy, rfl⟩
        exact ⟨g, hg, a * n, mul_mem ha hn, y * b, mul_mem hy hb, by group⟩
    refine ⟨_, ⟨fun x a ha => iv x a (hΓ ha), ?_, ?_⟩, iv, fun g hg => if_pos ⟨g, hg, 1, one_mem _, 1, one_mem _, by simp⟩, fun x => ?_⟩
    · refine (hT.biUnion fun g hg => fin g (hTA hg)).subset fun c hc => ?_
      obtain ⟨g, hg, q⟩ := of_not_not (mt (fun q => if_neg q) hc)
      exact Set.mem_biUnion hg q
    · intro x hx
      obtain ⟨g, hg, n, hn, y, hy, rfl⟩ := of_not_not (mt (fun q => if_neg q) hx)
      exact h2 _ (mul_mem (mul_mem (hHA hn) (hTA hg)) (hJ hy))
    · by_cases q : ∃ g ∈ T, ∃ n ∈ H, ∃ h ∈ J, x = n * g * h
      · exact Or.inr ⟨if_pos q, q⟩
      · exact Or.inl (if_neg q)
  obtain ⟨e, e1, e2, e3, -⟩ := ind _ (hf.2.1.image Quot.out) (by
    rintro _ ⟨c, hc, rfl⟩
    exact of_not_not (mt (hA _) hc))
  have a1 : ∀ x, f x ≠ 0 → e x = 1 := by
    intro x hx
    obtain ⟨a, ha, b, hb, q⟩ := exists_doubleCoset_out_eq_mul_mul Γ J x
    rw [← e1.1 x a ha b hb, ← q]
    refine e3 _ ⟨_, ?_, rfl⟩
    show f _ ≠ 0
    rwa [q, hf.1 x a ha b hb]
  have a2 : ∀ x, f' x ≠ 0 → e x = 1 := by
    intro x hx
    by_contra hne
    obtain ⟨t, t1, t2, t3, t4⟩ := ind {x} (Set.finite_singleton x) (Set.singleton_subset_iff.2 (of_not_not (mt (hA' _) hx)))
    have b1 : t * f = 0 := by
      funext y
      rcases t4 y with q | ⟨-, _, rfl, n, hn, z, hz, rfl⟩
      · simp [q]
      · have := mt (a1 _) ((e2 _ n hn z hz).symm ▸ hne)
        simp [of_not_not this]
    have b2 : t * f' = f' x • t := by
      funext y
      rcases t4 y with q | ⟨-, _, rfl, n, hn, z, hz, rfl⟩
      · simp [q]
      · simp [hf' _ n hn z hz, mul_comm]
    have := h t t1 t2
    rw [b1, b2, (m0 G Om Γ J t t t1).2.2.1] at this
    refine mul_ne_zero hx (mass_indicator_ne_zero Γ J t t1 (fun y => (t4 y).imp_right And.left) x (by simp [t3 x rfl])) ?_
    rw [← this]; simp [ms]
  have c1 : ∀ f : G → Om, (∀ x, f x ≠ 0 → e x = 1) → e * f = f := fun f a => funext fun x => by
    by_cases q : f x = 0
    · simp [q]
    · simp [a x q]
  have := h e e1 e2
  have k := (m0 G Om Γ J e f' e1).2.1 fun x a ha => hf' x a (hΓ ha)
  rw [c1 f' a2] at k this
  rw [c1 f a1] at this
  exact ⟨k, this⟩
end PadicSections.G.FunctionFieldLanglands.DoubleCosetMass
