import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
section
variable {G A : Type} [Group G] [CommGroup A] (b : G →* MulAut A) {T : Subgroup G}
def splCo (z : T → A) : Prop := ∀ x y, z (x * y) = z x * b x (z y)
def coboundaryStabilizer [T.Normal] (z : T → A) : Subgroup G where
  carrier := {d | ∃ c, ∀ x, z (MulAut.conjNormal d x) = b d (z x * c * (b x c)⁻¹)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro d d' ⟨c, h⟩ ⟨c', h'⟩
    refine ⟨c' * b d'⁻¹ c, fun x => ?_⟩
    rw [map_mul, MulAut.mul_apply, h, h']
    simp [mul_comm, mul_left_comm, mul_assoc]
  inv_mem' := by
    rintro d ⟨c, h⟩
    refine ⟨(b d c)⁻¹, fun x => ?_⟩
    have := h (MulAut.conjNormal d⁻¹ x)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
    rw [this]
    simp [mul_comm, mul_left_comm, mul_assoc]
variable {b}
theorem splCo.one {z : T → A} (h : splCo b z) : z 1 = 1 := by simpa using h 1 1
def splCo.ker {z : T → A} (h : splCo b z) : Subgroup T where
  carrier := {x | z x = 1}
  one_mem' := h.one
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [h, hx, hy]; simp
  inv_mem' := by
    intro x hx
    have := h x⁻¹ x
    simp only [Set.mem_ofPred_eq] at *
    rw [hx, inv_mul_cancel, h.one] at this
    simpa using this.symm
theorem splCo.le [T.Normal] {z : T → A} (h : splCo b z) : T ≤ coboundaryStabilizer b z := by
  intro d hd
  lift d to T using hd
  refine ⟨(z d⁻¹)⁻¹, fun x => ?_⟩
  have h1 : MulAut.conjNormal (d : G) x = d * x * d⁻¹ := Subtype.ext (by simp)
  have h2 := h d d⁻¹
  rw [mul_inv_cancel, h.one] at h2
  rw [h1, h, h, eq_inv_of_mul_eq_one_left h2.symm]
  simp [mul_comm, mul_left_comm, mul_assoc]
theorem splCo.cl [T.Normal] [TopologicalSpace G] [Pf G] {z : T → A} (h : splCo b z) (ho : ∀ᶠ x in nhds 1, z x = 1) (V : OpenNormalSubgroup G)
    (hV : ∀ x ∈ V, b x = 1) : IsClosed (coboundaryStabilizer b z : Set G) := by
  obtain ⟨O, hO, h1⟩ := (mem_nhds_subtype _ _ _).1 ho
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
  refine Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (H₁ := (U ⊓ V).toSubgroup) ?_ (U ⊓ V).isOpen)
  intro d hd
  refine ⟨1, fun x => ?_⟩
  have hm : d * (x * d⁻¹ * (x : G)⁻¹) ∈ (U ⊓ V).toSubgroup := mul_mem hd ((U ⊓ V).isNormal'.conj_mem _ (inv_mem hd) _)
  have e : ((MulAut.conjNormal d x * x⁻¹ : T) : G) = d * (x * d⁻¹ * (x : G)⁻¹) := by simp [mul_assoc]
  have h2 : z (MulAut.conjNormal d x * x⁻¹) = 1 := h1 (hU _ (by
    rw [e, Subgroup.coe_one, map_one]; exact ((QuotientGroup.eq_one_iff _).2 hm.1).symm))
  have := h (MulAut.conjNormal d x * x⁻¹) x
  rw [inv_mul_cancel_right, h2, e, hV _ hm.2] at this
  rw [this, hV d hd.2]; simp
variable (b) {N : Type} [CommGroup N] [T.Normal] [TopologicalSpace G] (q : N →* A) (j : N →* T) (D : Subgroup G)
def cocycleExtendableSubgroup : Subgroup (N →* N) where
  carrier := {e | ∃ z, splCo b z ∧ (∀ᶠ x in nhds 1, z x = 1) ∧ (∀ n, z (j n) = q (e n)) ∧ D ≤ coboundaryStabilizer b z}
  one_mem' := ⟨fun _ => 1, fun _ _ => by simp, by simp, by simp, fun d _ => ⟨1, by simp⟩⟩
  mul_mem' := by
    rintro e e' ⟨z, h1, h2, h3, h4⟩ ⟨z', g1, g2, g3, g4⟩
    refine ⟨fun x => z x * z' x, fun x y => ?_, ?_, fun n => by simp [h3, g3], fun d hd => ?_⟩
    · simp only [h1 x y, g1 x y]; simp [mul_comm, mul_left_comm, mul_assoc]
    · filter_upwards [h2, g2] with x h h'; simp [h, h']
    · obtain ⟨c, hc⟩ := h4 hd
      obtain ⟨c', hc'⟩ := g4 hd
      exact ⟨c * c', fun x => by simp only [hc, hc']; simp [mul_comm, mul_left_comm, mul_assoc]⟩
  inv_mem' := by
    rintro e ⟨z, h1, h2, h3, h4⟩
    refine ⟨fun x => (z x)⁻¹, fun x y => ?_, ?_, fun n => by simp [h3], fun d hd => ?_⟩
    · simp only [h1 x y]; simp [mul_comm]
    · filter_upwards [h2] with x h; simp [h]
    · obtain ⟨c, hc⟩ := h4 hd
      exact ⟨c⁻¹, fun x => by simp only [hc]; simp [mul_comm, mul_left_comm, mul_assoc]⟩
omit [T.Normal] in
theorem spl_cc [IsTopologicalGroup G] [T.Normal] (d : G) : Continuous (MulAut.conjNormal d : T → T) :=
  continuous_induced_rng.2 (by
    have : (Subtype.val ∘ (MulAut.conjNormal d : T → T)) = fun x : T => d * x * d⁻¹ := funext fun x => by simp
    rw [this]; fun_prop)
theorem conj_mem_cocycleExtendableSubgroup [IsTopologicalGroup G] [D.Normal] (a : G →* MulAut N) (hq : ∀ d x, q (a d x) = b d (q x)) (hj : ∀ d x, j (a d x) = MulAut.conjNormal d (j x))
    (ψ : G) (e : N →* N) (he : e ∈ cocycleExtendableSubgroup b q j D) : (a ψ).toMonoidHom.comp (e.comp (a ψ⁻¹).toMonoidHom) ∈ cocycleExtendableSubgroup b q j D := by
  obtain ⟨z, h1, h2, h3, h4⟩ := he
  refine ⟨fun x => b ψ (z (MulAut.conjNormal ψ⁻¹ x)), fun x y => ?_, ?_, fun n => ?_, fun d hd => ?_⟩
  · simp only [map_mul, h1 _ _]; simp
  · have := (spl_cc (T := T) ψ⁻¹).tendsto 1
    rw [map_one] at this
    filter_upwards [this.eventually h2] with x h
    rw [h, map_one]
  · simp only [← hj, h3, ← hq]; rfl
  · obtain ⟨c, hc⟩ := h4 (Subgroup.Normal.conj_mem' inferInstance d hd ψ)
    refine ⟨b ψ c, fun x => ?_⟩
    have := hc (MulAut.conjNormal ψ⁻¹ x)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_right, map_mul, MulAut.mul_apply] at this
    simp only [this]; simp
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F)
def surfaceGeneratorFamily : Fin g ⊕ Fin g ⊕ Fin n → F := Sum.elim S.a (Sum.elim S.b fun i => S.c i (ofAdd 1))
def surfaceRelationWord₃ {D : Type} [Group D] (x : Fin g ⊕ Fin g ⊕ Fin n → D) : D := CuspidalExtension.rel (fun i => x (.inl i)) (fun i => x (.inr (.inl i))) fun i => x (.inr (.inr i))
theorem map_surfaceRelationWord {D E : Type} [Group D] [Group E] (f : D →* E) (x : Fin g ⊕ Fin g ⊕ Fin n → D) : f (surfaceRelationWord₃ x) = surfaceRelationWord₃ fun i => f (x i) := CuspidalExtension.map_rel _ _ _ f
omit [Pf F] in
theorem surfaceRelationWord_generators_eq_one : surfaceRelationWord₃ (surfaceGeneratorFamily S) = 1 := S.one
theorem mem_of_isClosed_of_surfaceGeneratorFamily_mem (H : Subgroup F) (hc : IsClosed (H : Set F)) (h : ∀ i, surfaceGeneratorFamily S i ∈ H) (x : F) : x ∈ H := by
  have : Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1)) ≤ H := (Subgroup.closure_le _).2 (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [h (.inl i), h (.inr (.inl i)), h (.inr (.inr i))])
  exact closure_minimal this hc (S.dense x)
variable {P N : Type} [Group P] [TopologicalSpace P] [Pf P] [CommGroup N] [TopologicalSpace N] [Pf N] (j : N →ₜ* P) (t : P →ₜ* F)
theorem exists_pow_prime_pow_mem_nhds_one (h : IsProPGroup₃ p P) (x : P) {O : Set P} (hO : O ∈ nhds 1) : ∃ k, x ^ p ^ k ∈ O := by
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
  obtain ⟨k, hk⟩ := isPGroup_quotient_of_Pp h V (QuotientGroup.mk' _ x)
  exact ⟨k, hV _ (by rw [map_one, map_pow, hk])⟩
theorem proP_of_extension_of_proP (hF : IsProPGroup₃ p F) (hN : IsProPGroup₃ p N) (hs : Function.Surjective t) (hk : ∀ y, t y = 1 ↔ ∃ x, j x = y) : IsProPGroup₃ p P := Pp_of_pow_prime_pow_mem_nhds fun x O hO => by
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
  have ho : IsOpenMap t := MonoidHom.isOpenMap_of_sigmaCompact t.toMonoidHom hs t.continuous
  obtain ⟨k, v, hv, e⟩ := exists_pow_prime_pow_mem_nhds_one hF (t x) ((ho _ V.isOpen).mem_nhds ⟨1, V.toSubgroup.one_mem, map_one t⟩)
  obtain ⟨m, hm⟩ := (hk (x ^ p ^ k * v⁻¹)).1 (by rw [map_mul, map_inv, map_pow, e, mul_inv_cancel])
  obtain ⟨l, hl⟩ := exists_pow_prime_pow_mem_nhds_one hN m ((V.isOpen.preimage j.continuous).mem_nhds (by simp))
  refine ⟨k + l, hV _ ?_⟩
  have h1 : QuotientGroup.mk' V.toSubgroup v = 1 := (QuotientGroup.eq_one_iff _).2 hv
  have h2 : QuotientGroup.mk' V.toSubgroup (j (m ^ p ^ l)) = 1 := (QuotientGroup.eq_one_iff _).2 hl
  rw [map_pow, hm, map_pow, map_mul, map_inv, h1, inv_one, mul_one] at h2
  rw [map_one, pow_add, pow_mul, map_pow, h2]
omit [Pf N] in
theorem spl_gen (hk : ∀ y, t y = 1 ↔ ∃ x, j x = y) {x : Fin g ⊕ Fin g ⊕ Fin n → P} (hx : ∀ i, t (x i) = surfaceGeneratorFamily S i) (H : Subgroup P) (hc : IsClosed (H : Set P))
    (h : ∀ i, x i ∈ H) (y : P) : ∃ m, ∃ s ∈ H, y = j m * s := by
  obtain ⟨s, hs, e⟩ := mem_of_isClosed_of_surfaceGeneratorFamily_mem S (H.map t.toMonoidHom) (hc.isCompact.image t.continuous).isClosed (fun i => ⟨x i, h i, hx i⟩) (t y)
  obtain ⟨m, hm⟩ := (hk (y * s⁻¹)).1 (by rw [map_mul, map_inv, ← e]; exact mul_inv_cancel _)
  exact ⟨m, s, hs, by rw [hm, inv_mul_cancel_right]⟩
theorem spl_key (hP : IsProPGroup₃ p P) (hi : Function.Injective j) (hk : ∀ y, t y = 1 ↔ ∃ x, j x = y) {x : Fin g ⊕ Fin g ⊕ Fin n → P} (hx : ∀ i, t (x i) = surfaceGeneratorFamily S i)
    (M : Subgroup N) (hM : IsOpen (M : Set N)) (hn : ∀ y, ∀ m ∈ M, ∃ m' ∈ M, j m' = y * j m * y⁻¹) (hr : ∃ m ∈ M, j m = surfaceRelationWord₃ x) :
    ∃ H : Subgroup P, IsOpen (H : Set P) ∧ (∀ i, x i ∈ H) ∧ ∀ m, j m ∈ H ↔ m ∈ M := by
  have he : Topology.IsEmbedding j := (j.continuous.isClosedEmbedding hi).isEmbedding
  obtain ⟨O, hO, h1⟩ := (he.isInducing.nhds_eq_comap 1 ▸ hM.mem_nhds M.one_mem : (M : Set N) ∈ (nhds (j 1)).comap j)
  rw [map_one] at hO
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
  let π := QuotientGroup.mk' V.toSubgroup
  let U₀ : Subgroup P := (M.map (π.comp j.toMonoidHom)).comap π
  have hU (m) : j m ∈ U₀ ↔ m ∈ M := ⟨by
    rintro ⟨m', h2, h3⟩
    have h4 : π (j m') = π (j m) := h3
    have : m'⁻¹ * m ∈ M := h1 (hV _ (by change π 1 = π _; rw [map_mul, map_inv, map_mul, map_inv, h4, map_one, inv_mul_cancel]))
    simpa using mul_mem h2 this, fun h => ⟨m, h, rfl⟩⟩
  let U : OpenNormalSubgroup P := ⟨⟨U₀, Subgroup.isOpen_mono (H₁ := V.toSubgroup) (fun y hy => ⟨1, M.one_mem, by
      rw [map_one]; exact ((QuotientGroup.eq_one_iff _).2 hy).symm⟩) V.isOpen⟩, ⟨by
    rintro y ⟨m, h2, h3⟩ w
    obtain ⟨m', h4, h5⟩ := hn w m h2
    have h6 : π (j m) = π y := h3
    exact ⟨m', h4, by change π (j m') = _; rw [h5, map_mul, map_mul, h6, ← map_mul, ← map_mul]⟩⟩⟩
  have := finite_quotient_openNormalSubgroup U
  have : U.toSubgroup.Normal := U.isNormal'
  let ρ := QuotientGroup.mk' U.toSubgroup
  obtain ⟨r, hr, hr'⟩ := hr
  have h0 : surfaceRelationWord₃ (fun i => ρ (x i)) = 1 := by
    rw [← map_surfaceRelationWord, ← hr']; exact (QuotientGroup.eq_one_iff _).2 ((hU r).2 hr)
  obtain ⟨σ, s0, s1, s2, s3⟩ := (S.univ _ (isPGroup_quotient_of_Pp hP U) _ _ _ h0).exists
  refine ⟨ρ.eqLocus (σ.comp t.toMonoidHom), ?_, fun i => ?_, fun m => ?_⟩
  · exact ((isLocallyConstant_quotient_mk_openNormalSubgroup U).prodMk (s0.comp_continuous t.continuous)) {w | w.1 = w.2}
  · change ρ (x i) = σ (t (x i))
    rw [hx]
    rcases i with i | i | i
    exacts [(s1 i).symm, (s2 i).symm, (s3 i).symm]
  · change ρ (j m) = σ (t (j m)) ↔ _
    rw [(hk _).2 ⟨m, rfl⟩, map_one, ← hU]
    exact QuotientGroup.eq_one_iff _
end
end ProPGrothendieck.MarkedExtensions₂
