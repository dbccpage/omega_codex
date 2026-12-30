import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.KernelCochain
noncomputable section
open scoped Classical
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.KernelFaces
open Ch ArtinAllFields.Cx KernelFaceDefs
variable {K A k : Type} {p j a b N : ℕ} [Field K] [NumberField K] [CommRing A] {T : Set (Pl K)}

section
variable {F : CoordSubspace K (a + b) × CoordSubspace K (a + b)} {G : CoordSubspace K (a + b)} {l : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K} {w : Matrix (Fin a) (Fin b) K} {z : Fin (a + b) → K}
theorem vec_ext {x} (h : z ∘ Fin.castAdd b = x ∘ Fin.castAdd b) (k : z ∘ Fin.natAdd a = x ∘ Fin.natAdd a) : z = x := funext (Fin.addCases (congrFun h) (congrFun k))
theorem mem_pr₁ (h : z ∈ std K a b) : z ∘ Fin.castAdd b ∈ pr₁ G ↔ z ∈ G :=
  ⟨fun ⟨x, m, e⟩ => vec_ext (z := x) (x := z) e ((mem_std.1 m.2).trans (mem_std.1 h).symm) ▸ m.1, fun m => ⟨z, ⟨m, h⟩, rfl⟩⟩
theorem mem_pr₂ (h : std K a b ≤ G) : z ∘ Fin.natAdd a ∈ pr₂ G ↔ z ∈ G := SetLike.ext_iff.1 (Submodule.comap_map_eq_self h) z

theorem parab_lo (h : F.1 ≤ std K a b) : tri l w ∈ parab F ↔ l.1 ∈ parab (pr₁ F.1, pr₁ F.2) := by
  have e (z) (m : z ∈ F.1) : tri l w *ᵥ z ∈ F.2 ↔ l.1 *ᵥ z ∘ Fin.castAdd b ∈ pr₁ F.2 := by
    rw [← mem_pr₁ (mem_parab_std.2 ⟨l, w, rfl⟩ z (h m)), (tri_mulVec ..).1, mem_std.1 (h m), mulVec_zero, add_zero]
  exact ⟨fun k => by rintro _ ⟨z, m, rfl⟩; exact (e z m.1).1 (k z m.1), fun k z m => (e z m).2 (k _ ((mem_pr₁ (h m)).2 m))⟩

theorem parab_hi (h : std K a b ≤ F.2) : tri l w ∈ parab F ↔ l.2 ∈ parab (pr₂ F.1, pr₂ F.2) :=
  .symm (Set.forall_mem_image.trans (forall₂_congr fun z _ => by rw [← mem_pr₂ h, (tri_mulVec ..).2]; rfl))

theorem nilrad_lo (h : F.1 ≤ std K a b) {x} (m : x ∈ nilrad (pr₁ F.1, pr₁ F.2)) : tri (x, 0) 0 ∈ nilrad F :=
  ⟨fun z e => vec_ext (x := 0) (by simpa [tri_mulVec] using m.1 _ ((mem_pr₁ (h e)).2 e)) (by simp [tri_mulVec]),
    fun z _ => (mem_pr₁ (by simp [mem_std, tri_mulVec])).1 (by simpa [tri_mulVec] using m.2 (z ∘ Fin.castAdd b) trivial)⟩

theorem nilrad_hi (h : std K a b ≤ F.2) {x} (m : x ∈ nilrad (pr₂ F.1, pr₂ F.2)) : tri (0, x) 0 ∈ nilrad F :=
  ⟨fun z e => vec_ext (x := 0) (by simp [tri_mulVec]) ((tri_mulVec ..).2.trans (m.1 _ ⟨z, e, rfl⟩)),
    fun z _ => (mem_pr₂ h).1 (by rw [(tri_mulVec ..).2]; exact m.2 _ trivial)⟩

theorem lo_or_hi (h : ∀ w, tri 0 w ∈ parab F) : F.1 ≤ std K a b ∨ std K a b ≤ F.2 := or_iff_not_imp_left.2 fun n x m => by
  obtain ⟨z, hz, n⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨i, (e : z (.natAdd a i) ≠ 0)⟩ := ne_iff.1 (mem_std.not.1 n)
  convert h (vecMulVec (x ∘ Fin.castAdd b) (Pi.single i (z (.natAdd a i))⁻¹)) z hz
  exact vec_ext (by simp [tri_mulVec, vecMulVec_mulVec, e]) (by simp [tri_mulVec, mem_std.1 m])
end

variable {l : LeviMatrix₄ K a b} {w : Rad K a b} {y : Mat K N N}

theorem near_univ : Near T .univ y := map_mem_closure (continuous_const_smul (idem T)) (denseRange_rationalRadical y) (by rintro _ ⟨x, rfl⟩; exact ⟨x, trivial, rfl⟩)

theorem near_tri {U U' W} (h : Near T U l.1) (h' : Near T U' l.2) (e : ∀ x ∈ U, ∀ x' ∈ U', ∀ w, tri (x, x') w ∈ W) : Near T W (tri l w) := by
  rw [Near, smul_tri]
  refine map_mem_closure₂ (f := fun (l : LeviMatrix₄ K a b) (w : Rad K a b) => tri l (idem T • w)) (continuous_tri continuous_fst (by fun_prop))
    (closure_prod_eq.ge (Set.mk_mem_prod h h')) (denseRange_rationalRadical w) ?_
  rintro ⟨_, _⟩ ⟨⟨x, m, rfl⟩, x', m', rfl⟩ _ ⟨w, rfl⟩
  exact ⟨_, e x m x' m' w, by simp only [map_tri, smul_tri]; rfl⟩

theorem near_smul {F} (h : Near T (parab F) y) (z : Af K) : Near T (parab F) (z • y) := by
  rw [Near, smul_comm]
  refine map_mem_closure₂ (f := fun (z : Af K) (y : Mat K N N) => z • y) continuous_smul (ArtinSoluble.Z.K.Ad.denseRange_algebraMap z) h ?_
  rintro _ ⟨z, rfl⟩ _ ⟨x, m, rfl⟩
  exact ⟨z • x, (parabS K F).smul_mem z m, by ext1; simp only [Matrix.smul_apply, map_apply, smul_eq_mul, map_mul, mul_left_comm]⟩

theorem rel_tri {g h} (r : Tr.Rel T l.1 g) (r' : Tr.Rel T l.2 h) (w) :
    ∃ G, Tr.Rel T (tri l w) G ∧ G.det = g.det * h.det ∧ G⁻¹.val = tri (g⁻¹.val, h⁻¹.val) (-(g⁻¹.val * w * h⁻¹.val)) := by
  refine ⟨Op.rad (w * h⁻¹.val) * Op.levi (g, h), ?_, det_par .., ?_⟩
  · rw [Tr.Rel, val_par, Matrix.mul_assoc, h.inv_mul, Matrix.mul_one, smul_tri, smul_tri]; exact congrArg (tri · _) (Prod.ext r r')
  · rw [_root_.mul_inv_rev, ← map_inv, rad_inv, Units.val_mul, val_rad, val_levi, tri_mul]; simp [Matrix.mul_assoc, -coe_units_inv]

theorem dom_of_det (h : y ∈ dom p j K N) (e : y.det = l.1.det * l.2.det) : l ∈ dom p j K a ×ˢ dom p j K b := by
  simp only [dom, Set.mem_setOf_eq, e, map_mul, mul_ne_zero_iff] at h
  obtain ⟨h, v, m, k⟩ := h
  exact ⟨⟨fun v m => (h v m).1, v, m, k.1⟩, fun v m => (h v m).2, v, m, k.2⟩

theorem smul_dom (z : (Af K)ˣ) : z.val • y ∈ dom p j K N ↔ y ∈ dom p j K N := by simp [dom, fun v => (z.isUnit.map (ev v)).ne_zero]

theorem idem_wild {z : (Af K)ˣ} (h : part (wild p K)ᶜ z = 1) (le : T ⊆ (wild p K)ᶜ) : idem T • z.val • y = idem T • y := by
  rw [← smul_assoc, Lc.part_eq_iff.1 (show part T z = part T 1 by rw [← h, part_part, Set.inter_eq_left.2 le]), smul_assoc, Units.val_one, one_smul]

variable [Field k] [Algebra k K]
theorem has_smul {z : (Af K)ˣ} (h : part (wild p K)ᶜ z = 1) {U : Submodule k _} : Has p j U (z.val • y) ↔ Has p j U y := by
  rw [Has, Near, idem_wild h (Set.compl_subset_compl.2 fun _ m => wild_mul.ge (.inl m))]; rfl

theorem smul_supp [hp : Fact p.Prime] (ne : ¬ p ∣ j) {z : (Af K)ˣ} (h : part (wild p K)ᶜ z = 1) {s : List (MatrixSiteVertex k K N)} (m : y ∈ supp p j T s) : z.val • y ∈ supp p j T s := by
  refine ⟨(has_smul h).2 m.1, ?_, fun F e => near_smul (m.2.2 F e) _⟩
  obtain ⟨u, w, e⟩ := (hp.out.coprime_iff_not_dvd.2 ne).cast (R := NumberField.RingOfIntegers K)
  rw [Kills, smul_sub, idem_wild h (T := wild j K) fun v a b => v.isPrime.one_notMem (e ▸ add_mem (v.asIdeal.mul_mem_left u b) (v.asIdeal.mul_mem_left w a)), ← smul_sub]
  exact m.2.1

theorem isFull_site {χ : Kˣ →* A} : IsFull (site p j k N χ T) where
  all _ := trivial
  supp {s t} le _ h := ⟨near_mono h.1 (biSup_mono le : ⨆ v ∈ t, v.2 ≤ ⨆ v ∈ s, v.2), near_mono h.2.1 fun _ z l m => z l ((biInf_mono le : ⨅ v ∈ s, v.2 ≤ ⨅ v ∈ t, v.2) m),
    fun F e => h.2.2 F fun v m => e v (le m)⟩
  sym := Set.forall_mem_range.2 fun γ => ⟨(moveHomeo _ γ).bijective, (Group.isUnit _).map χ⟩

variable (k) in
def triLinearMap : (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) × Matrix (Fin a) (Fin b) K →ₗ[k] SquareMatrix₁₃ (a + b) K := ⟨⟨uncurry tri, fun _ _ => (tri_add ..).symm⟩, fun _ _ => (smul_tri ..).symm⟩

theorem mem_above {E : Set (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)} {x} : x ∈ above k E ↔ ∃ l ∈ Submodule.span k E, ∃ w, x = tri l w := by
  rw [above, ← Set.image_uncurry_prod]
  change x ∈ Submodule.span k (triLinearMap k '' _) ↔ _
  rw [Submodule.span_image, Submodule.span_prod_eq _ (Set.mem_insert _ _) (Set.mem_univ _), Submodule.span_insert_zero, Submodule.span_univ]
  exact ⟨fun ⟨z, m, e⟩ => ⟨z.1, m.1, z.2, e.symm⟩, fun ⟨l, m, w, e⟩ => ⟨(l, w), ⟨m, trivial⟩, e.symm⟩⟩

def leviVertexPair (v : MatrixSiteVertex k K (a + b)) : MatrixSiteVertex k K a × MatrixSiteVertex k K b :=
  ((lv₁ v.1, v.2.map (⟨⟨fun x => (unblock x).1.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : _ →ₗ[k] SquareMatrix₁₃ a K)),
    (lv₂ v.1, v.2.map (⟨⟨fun x => (unblock x).1.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : _ →ₗ[k] SquareMatrix₁₃ b K)))

structure Splits (W : Submodule k (SquareMatrix₁₃ (a + b) K)) (U : Submodule k (SquareMatrix₁₃ a K)) (U' : Submodule k (SquareMatrix₁₃ b K)) : Prop where
  le : ∀ x ∈ W, ∃ l w, x = tri l w
  mem : ∀ l w, tri l w ∈ W ↔ l.1 ∈ U ∧ l.2 ∈ U'

theorem splits_iff {W U U'} : Splits (k := k) (K := K) (a := a) (b := b) W U U' ↔ W = above k (U.prod U') := by
  simp only [SetLike.ext_iff, mem_above, Submodule.span_eq]
  exact ⟨fun h x => ⟨fun m => let ⟨l, w, e⟩ := h.le x m; ⟨l, (h.mem l w).1 (e ▸ m), w, e⟩, fun ⟨l, m, w, e⟩ => e ▸ (h.mem l w).2 m⟩,
    fun h => ⟨fun x m => ((h x).1 m).imp fun _ => And.right, fun l w => (h _).trans ⟨fun ⟨_, m, _, e⟩ => (tri_inj.1 e).1 ▸ m, fun m => ⟨l, m, w, rfl⟩⟩⟩⟩

theorem Splits.levi {v : MatrixSiteVertex k K (a + b)} {U U'} (h : Splits v.2 U U') : leviVertexPair v = ((lv₁ v.1, U), (lv₂ v.1, U')) := by
  have e (x) (m : x ∈ v.2) : (unblock x).1.1 ∈ U ∧ (unblock x).1.2 ∈ U' := by obtain ⟨l, w, rfl⟩ := h.le x m; rwa [unblock_tri, ← h.mem l w]
  exact Prod.ext (Prod.ext rfl (le_antisymm (Submodule.map_le_iff_le_comap.2 fun x m => (e x m).1) fun x m => ⟨_, (h.mem (x, 0) 0).2 ⟨m, zero_mem _⟩, Matrix.ext (tri_cc _ _)⟩))
    (Prod.ext rfl (le_antisymm (Submodule.map_le_iff_le_comap.2 fun x m => (e x m).2) fun x m => ⟨_, (h.mem (0, x) 0).2 ⟨zero_mem _, m⟩, Matrix.ext (tri_nn _ _)⟩))

theorem Splits.act {v : MatrixSiteVertex k K (a + b)} {U U'} (h : Splits v.2 U U') {γ} (m : γ ∈ PP K a b) (n : v.1 ∈ PP K a b) :
    leviVertexPair (v.act γ) = (leviVertexPair v).map (MatrixSiteVertex.act (lv₁ γ)) (MatrixSiteVertex.act (lv₂ γ)) := by
  have e (x) (hx : x ∈ v.2) : (unblock (γ.2.val * x * γ.1⁻¹.val)).1 = ((lv₁ γ).2.val * (unblock x).1.1 * (lv₁ γ).1⁻¹.val, (lv₂ γ).2.val * (unblock x).1.2 * (lv₂ γ).1⁻¹.val) := by
    obtain ⟨l, w, rfl⟩ := h.le x hx
    obtain ⟨_, _⟩ := γ
    obtain ⟨⟨_, g, rfl⟩, _, g', rfl⟩ := mem_parabolicPair_iff.1 m
    simp only [lv₁, lv₂, parts_eq, _root_.mul_inv_rev, ← map_inv, rad_inv, Units.val_mul, val_rad, val_levi, tri_mul, unblock_tri, one_mul, mul_one]; rfl
  refine Prod.ext (Prod.ext (leviPart_mul₃ m n).1 (SetLike.ext' ?_)) (Prod.ext (leviPart_mul₃ m n).2 (SetLike.ext' ?_)) <;>
    simp only [leviVertexPair, MatrixSiteVertex.act, Prod.map, Submodule.map_coe, Set.image_image]
  exacts [Set.image_congr fun x m => congrArg Prod.fst (e x m), Set.image_congr fun x m => congrArg Prod.snd (e x m)]

theorem splits_toMV_leviKx {v : Kx (a + b) (a + b) K} (h : (std K a b, std K a b) ∈ v.fl) : Splits (filteredMapsVertex k v).2 (filteredMapsVertex k (faceLeviKernelPair v).1).2 (filteredMapsVertex k (faceLeviKernelPair v).2).2 := by
  refine ⟨fun x m => mem_parab_std.1 (mem_toMV_iff_forall_mem_parab.1 m _ h), fun l w => ?_⟩
  simp only [mem_toMV_iff_forall_mem_parab]
  refine .trans ?_ (forall₂_and.trans (and_congr Set.forall_mem_image Set.forall_mem_image).symm)
  refine forall₂_congr fun F m => (v.3.total m h).elim (fun le => (parab_lo le.1).trans (and_iff_left ?_).symm) fun le => (parab_hi le.2).trans (and_iff_right fun x _ => ?_).symm
  · rintro _ ⟨x, m, rfl⟩; rw [LinearMap.mem_ker.1 (le.1 m), mulVec_zero]; exact zero_mem _
  · have : Fin.append (l.1 *ᵥ x) 0 ∈ std K a b := mem_std.2 (funext (Fin.append_right _ _))
    exact ⟨_, ⟨le.2 this, this⟩, funext (Fin.append_left _ _)⟩

theorem sup_map_le {V : Type} {π : V → MatrixSiteVertex k K N} {s : List V} {U x} (m : x ∈ ⨆ v ∈ s.map π, v.2) (le : ∀ v ∈ s, (π v).2 ≤ U) : x ∈ U := by
  revert x; change ⨆ v ∈ s.map π, v.2 ≤ U
  rwa [iSup₂_le_iff, List.forall_mem_map]

theorem tri_supp [NeZero j] {s : List (MatrixSiteVertex k K (a + b))} (ne : s ≠ []) (sp : ∀ v ∈ s, Splits v.2 (leviVertexPair v).1.2 (leviVertexPair v).2.2) (d : l ∈ dom p j K a ×ˢ dom p j K b)
    (h : l.1 ∈ supp p j T ((s.map leviVertexPair).map Prod.fst)) (h' : l.2 ∈ supp p j T ((s.map leviVertexPair).map Prod.snd)) : tri l w ∈ supp p j T s := by
  obtain ⟨u, hu⟩ := s.exists_mem_of_ne_nil ne
  rw [List.map_map] at h h'
  have m₀ (w) := ((sp u hu).mem 0 w).2 ⟨zero_mem _, zero_mem _⟩
  refine ⟨near_tri h.1 h'.1 fun x m x' m' w => ?_, ?_, fun F e => ?_⟩
  · have le := le_iSup₂ (f := fun (v : MatrixSiteVertex k K (a + b)) (_ : v ∈ s) => v.2)
    generalize ⨆ v ∈ s, v.2 = W at le
    let W' : Submodule k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) := W.comap (triLinearMap k ∘ₗ .inl k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) _)
    have e : tri (x, 0) 0 ∈ W := sup_map_le (U := W'.comap (.inl k (SquareMatrix₁₃ a K) (SquareMatrix₁₃ b K))) m fun v hv x m => le v hv (((sp v hv).mem (x, 0) 0).2 ⟨m, zero_mem _⟩)
    have e' : tri (0, x') 0 ∈ W := sup_map_le (U := W'.comap (.inr k (SquareMatrix₁₃ a K) (SquareMatrix₁₃ b K))) m' fun v hv x m => le v hv (((sp v hv).mem (0, x) 0).2 ⟨zero_mem _, m⟩)
    simpa [tri_add] using add_mem (add_mem e e') (le u hu (m₀ w))
  · obtain ⟨g, r⟩ := exists_rel (Lc.finite_wild j K) (dom_wild d.1).2
    obtain ⟨g', r'⟩ := exists_rel (Lc.finite_wild j K) (dom_wild d.2).2
    obtain ⟨G, R, -, e⟩ := rel_tri r r' w
    have kl {N y g} (r : Tr.Rel (N := N) (wild j K) y g) {U : Submodule k _} : Kills j U y ↔ Near (wild j K) {ξ | ∀ l ∈ U, Algebra.trace ℚ K (ξ * l).trace = 0} g⁻¹.val := by
      rw [Kills, Near, rel_inv r, idem_smul_splice, Near]
    rw [kl R, e]
    refine near_tri ((kl r).1 h.2.1) ((kl r').1 h'.2.1) fun x m x' m' w z hz => ?_
    simp only [Set.mem_setOf_eq, Submodule.mem_iInf, List.forall_mem_map] at m m' hz
    obtain ⟨z, w', rfl⟩ := (sp u hu).le z (hz u hu)
    have t (l : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) (w) : (tri l w).trace = l.1.trace + l.2.trace := by simp [trace, Fin.sum_univ_add]
    replace hz := fun v m => ((sp v m).mem ..).1 (hz v m)
    simp [tri_mul, t, m _ fun v m => (hz v m).1, m' _ fun v m => (hz v m).2]
  rcases lo_or_hi fun w => (e u hu).2 (m₀ w) with le | le
  · refine near_tri (h.2.2 _ (List.forall_mem_map.2 fun v m => ?_)) near_univ fun x m _ _ _ => (parab_lo le).2 m
    exact ⟨fun x n => (((sp v m).mem ..).1 ((e v m).1 (nilrad_lo le n))).1, fun x n => (parab_lo le).1 ((e v m).2 (((sp v m).mem (x, 0) 0).2 ⟨n, zero_mem _⟩))⟩
  · refine near_tri near_univ (h'.2.2 _ (List.forall_mem_map.2 fun v m => ?_)) fun _ _ x m _ => (parab_hi le).2 m
    exact ⟨fun x n => (((sp v m).mem ..).1 ((e v m).1 (nilrad_hi le n))).2, fun x n => (parab_hi le).1 ((e v m).2 (((sp v m).mem (0, x) 0).2 ⟨zero_mem _, n⟩))⟩

end ArtinAllFields.EF.Op.KernelFaces
