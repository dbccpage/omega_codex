import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Pairing
noncomputable section
open Filter Function Topology Set
open ArtinSoluble.Z.K (cob_sub cob_map cob_smul)
open ArtinSoluble.L.Op.FiniteDomination hiding Ch dl ex bd mp sp
namespace ArtinAllFields.Ch.PD
variable {Γ I V M : Type} [Group Γ] [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set V} {D n : ℕ} {B B' : Set X} {s t : List X} {p : X}
  {α β : List X → ℤ} {x : List X → M}

theorem mem_hull (h : p ∈ s) : p ∈ hull s := subset_convexHull _ _ (mem_image_of_mem _ h)
@[simp] theorem hull_nil : hull ([] : List X) = ∅ := by simp [hull]
theorem ne_nil_of_hull (h : p ∈ hull s) : s ≠ [] := by rintro rfl; simp at h

theorem hull_min {C : Set V} (cv : Convex ℝ C) (h : ∀ y ∈ s, y.1 ∈ C) (m : p ∈ hull s) : p.1 ∈ C := convexHull_min (image_subset_iff.2 h) cv m

theorem hull_le (h : ∀ y ∈ t, y ∈ hull s) : hull t ⊆ hull s := fun _ => hull_min (convex_convexHull _ _) h
theorem hull_mono (h : t ⊆ s) : hull t ⊆ hull s := hull_le fun _ m => mem_hull (h m)

theorem Cvx.hull (cv : Cvx B) (h : ∀ y ∈ s, y ∈ B) : hull s ⊆ B := fun _ m =>
  Subtype.val_injective.mem_set_image.1 (hull_min cv (fun y m => mem_image_of_mem _ (h y m)) m)

theorem image_hull (cv : Convex ℝ X) : Subtype.val '' hull s = convexHull ℝ (Subtype.val '' {x | x ∈ s}) :=
  image_preimage_eq_of_subset (by simpa using convexHull_min (Subtype.coe_image_subset _ _) cv)

theorem isConvex_hull (cv : Convex ℝ X) (s : List X) : Cvx (hull s) := by rw [Cvx, image_hull cv]; exact convex_convexHull _ _
theorem isConvex_singleton (p : X) : Cvx {p} := by simp [Cvx]

theorem isCompact_hull (cv : Convex ℝ X) (s : List X) : IsCompact (hull s) := by
  rw [Subtype.isCompact_iff, image_hull cv]; exact (s.finite_toSet.image _).isCompact_convexHull ℝ

theorem exists_compact_convex_nhds_subset [FiniteDimensional ℝ V] (op : IsOpen X) {U} (h : U ∈ 𝓝 p) : ∃ B ∈ 𝓝 p, B ⊆ U ∧ IsCompact B ∧ Cvx B := by
  obtain ⟨r, r0, k⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (op.isOpenMap_subtype_val.image_mem_nhds h)
  have e := image_preimage_eq_of_subset (k.trans (image_subset_range _ _))
  refine ⟨Subtype.val ⁻¹' _, continuousAt_subtype_val (Metric.closedBall_mem_nhds _ r0), fun y m => Subtype.val_injective.mem_set_image.1 (k m), ?_⟩
  rw [Subtype.isCompact_iff, Cvx, e]; exact ⟨isCompact_closedBall _ _, convex_closedBall _ _⟩

theorem CochainSupportedOn.mono (h : CochainSupportedOn B α) (k : B ⊆ B') : CochainSupportedOn B' α := fun s m => (h s m).imp fun _ => And.imp_left (k ·)
theorem CochainSupportedOn.sub (h : CochainSupportedOn B α) (k : CochainSupportedOn B β) : CochainSupportedOn B (α - β) := fun s m => (em (α s = 0)).elim (fun e => k s (by simpa [e] using m)) (h s)
theorem CochainSupportedOn.smul (h : CochainSupportedOn B α) (n : ℤ) : CochainSupportedOn B (n • α) := fun s m => h s (right_ne_zero_of_mul m)

theorem CochainSupportedOn.cob (h : CochainSupportedOn B α) : CochainSupportedOn B (cob α) := fun _ m =>
  let ⟨t, a, _, b⟩ := cob_ne m; (h t b).imp fun _ => And.imp_right (hull_mono a ·)

theorem closed_sub {α β : List I → ℤ} (a : cob α = 0) (b : cob β = 0) : cob (α - β) = 0 := funext fun _ => cob_sub.trans (by simp [a, b])
theorem closed_smul {α : List I → ℤ} (a : cob α = 0) (n : ℤ) : cob (n • α) = 0 := funext fun _ => (cob_smul n).trans (by simp [a])

namespace Orient
variable (o : Orient X D)

theorem mem (h : o.θ p s ≠ 0) : p ∈ hull s := by simpa using o.supp p s h

theorem tr_smul (cp : IsCompact B) (h : CochainSupportedOn B α) (cl : cob α = 0) (n : ℤ) : o.tr (n • α) = n * o.tr α := by
  simpa using (AddMonoidHom.ofMapSub (fun n : ℤ => o.tr (n • α)) fun a b => by
    rw [sub_smul]; exact o.tr_sub _ _ ⟨B, cp, h.smul a⟩ ⟨B, cp, h.smul b⟩ (closed_smul cl a) (closed_smul cl b)).apply_int _ n

theorem exists_cob (cp : IsCompact B) (cv : Cvx B) (h : CochainSupportedOn B α) (cl : cob α = 0) (m : p ∈ B) : ∃ β, CochainSupportedOn B β ∧ cob β = α - o.tr α • o.θ p := by
  have k := (o.supp p).mono (singleton_subset_iff.2 m)
  refine o.exact B _ cp cv (h.sub (k.smul _)) (closed_sub cl (closed_smul (o.closed p) _)) ?_
  rw [o.tr_sub _ _ ⟨B, cp, h⟩ ⟨B, cp, k.smul _⟩ cl (closed_smul (o.closed p) _), o.tr_smul cp k (o.closed p), o.tr_θ]; simp

end Orient

variable [MulAction Γ X] [MulAction Γ I]

namespace IsLin
variable (h : IsLin Γ X)
include h

theorem continuous : ContinuousConstSMul Γ X := ⟨fun γ => let ⟨A, e⟩ := h.lin γ; continuous_induced_rng.2 (by simp only [comp_def, e]; fun_prop)⟩

theorem hull_smul (γ : Γ) : γ • p ∈ hull (s.map (γ • ·)) ↔ p ∈ hull s := by
  have k (γ : Γ) {p : X} {s} (m : p ∈ hull s) : γ • p ∈ hull (s.map (γ • ·)) := by
    obtain ⟨A, e⟩ := h.lin γ
    rw [hull, mem_preimage, e]
    exact hull_min ((convex_convexHull _ _).linear_preimage A.toLinearMap) (fun y m => subset_convexHull _ _ ⟨_, List.mem_map_of_mem m, e y⟩) m
  exact ⟨fun m => by simpa only [inv_mv, inv_smul_smul] using k γ⁻¹ m, k γ⟩

theorem on_mv (γ : Γ) (k : CochainSupportedOn B α) : CochainSupportedOn ((γ • ·) ⁻¹' B) fun s => α (s.map (γ • ·)) := fun _ m =>
  let ⟨p, a, b⟩ := k _ m; ⟨γ⁻¹ • p, by simpa, (h.hull_smul γ).1 (by simpa)⟩

end IsLin

namespace IsProper
variable (h : IsProper Γ X)
include h

theorem free (γ : Γ) (p : X) (e : γ • p = p) : γ = 1 := h.tf γ (finite_powers.1 ((h.proper {p} isCompact_singleton).subset (by
  rintro _ ⟨j, rfl⟩; exact ⟨p, rfl, (MulAction.stabilizer Γ p).pow_mem e j⟩)))

theorem cancel : IsCancelSMul Γ X := isCancelSMul_iff_eq_one_of_smul_eq.2 h.free

theorem finite (cp : IsCompact B) (s : List X) : {γ : Γ | ∃ p ∈ B, p ∈ hull (s.map (γ • ·))}.Finite :=
  (h.proper _ (cp.union (isCompact_hull h.convex s))).subset fun γ ⟨p, a, b⟩ => ⟨γ⁻¹ • p, .inr ((h.hull_smul γ).1 (by simpa)), .inl (by simpa)⟩

theorem of_on (cp : IsCompact B) (k : CochainSupportedOn B α) : IsOrientationForm Γ α := fun s => (h.finite cp s).subset fun _ => k _

theorem of_θ (o : Orient X D) (p) : IsOrientationForm Γ (o.θ p) := h.of_on isCompact_singleton (o.supp p)

theorem near [FiniteDimensional ℝ V] (cof : Cof Γ x) (k : Off {p} x) : ∀ᶠ q in 𝓝 p, ∀ s, x s ≠ 0 → q ∉ hull s := by
  obtain ⟨B, nb, -, cp, -⟩ := exists_compact_convex_nhds_subset (p := p) h.isOpen univ_mem
  refine (cof.eventually (P := fun q s => p ∉ hull s → q ∉ hull s) fun s _ => ?_).mono fun q a s m => a s m (mt (k s p rfl) m)
  have (t : List X) : ∀ᶠ q in 𝓝 p, p ∉ hull t → q ∉ hull t := eventually_imp_distrib_left.2 (isCompact_hull h.convex t).isClosed.compl_mem_nhds
  filter_upwards [nb, (h.finite cp s).eventually_all.2 fun γ _ => this (s.map (γ • ·))] with q a b γ u v
  exact b γ ⟨q, a, v⟩ u v

theorem pair_eq (o : Orient X D) (cof : Cof Γ x) (cp : IsCompact B) (cv : Cvx B) (off : Off B (bdry x)) (k : CochainSupportedOn B α) (cl : cob α = 0) (m : p ∈ B) :
    pair α x = o.tr α • pair (o.θ p) x := by
  obtain ⟨β, a, b⟩ := o.exists_cob cp cv k cl m
  rw [← cof.pair_smul (h.of_θ o p), ← sub_eq_zero, ← cof.pair_sub (h.of_on cp k) (h.of_on isCompact_singleton ((o.supp p).smul _)), ← b,
    ← cof.pair_bdry (h.of_on cp a)]
  exact pair_eq_zero fun s u => by_contra fun v => let ⟨q, c, d⟩ := a s v; u (off s q c d)

end ArtinAllFields.Ch.PD.IsProper
