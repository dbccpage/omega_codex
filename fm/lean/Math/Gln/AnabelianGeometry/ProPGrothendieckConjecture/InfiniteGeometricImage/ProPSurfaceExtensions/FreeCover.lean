import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.UniversalNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields

noncomputable section
namespace ProPGrothendieck.SO.D
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SurfaceGroupFreeCover ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative
variable {p : ℕ} [hp : Fact p.Prime] {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R V : Subgroup Φ}
theorem Inv_linear_combination {l m : Φ → ℤ_[p]} (h : Inv R V l) (h' : Inv R V m) (a b : ℤ_[p]) : Inv R V fun z => a * l z + b * m z :=
  ⟨⟨(continuousOn_const.mul h.1.1).add (continuousOn_const.mul h'.1.1), fun y u z v => by simp only [h.1.2 y u z v, h'.1.2 y u z v]; ring⟩, fun y u z v => by simp only [h.2 y u z v, h'.2 y u z v]⟩
theorem invariant_comap_comp {M Ψ : Type} [AddCommGroup M] [TopologicalSpace M] [Group Ψ] [TopologicalSpace Ψ] {θ : Ψ →* Φ} (c : Continuous θ) (hB : ∀ y, θ y ∈ V) {η : Φ → M} (h : Inv R V η) : Inv (R.comap θ) ⊤ fun z => η (θ z) :=
  ⟨⟨h.1.1.comp c.continuousOn fun _ => id, fun y a z b => by simp only [map_mul, h.1.2 _ a _ b]⟩, fun u _ y a => by simp only [map_mul, map_inv, h.2 _ (hB u) _ a]⟩
theorem form_relator_eq_zero {M : Type} [AddCommGroup M] [TopologicalSpace M] {l : Φ → M} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn ⊤ l) {g} (x : AbsoluteGrothendieck.ProPSurfaceGroupDuality.Gen g 0 → Φ) : l (AbsoluteGrothendieck.ProPSurfaceGroupDuality.surfaceRelator₄ x) = 0 := by
  show MonoidHom.mk' (fun y => ofAdd (l y)) (fun y z => h.2 y trivial z trivial) _ = 1
  simp only [AbsoluteGrothendieck.ProPSurfaceGroupDuality.surfaceRelator₄, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
  simp
variable [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ] {U : ℕ → Subgroup Φ}
theorem exists_fixed_family_degree_one (T : IsCofinalOpenNormalTower R U) (hP : ProP p Φ) (hF : IsFreeProP p (⊤ : Subgroup Φ)) {x : Φ} (mx : x ∈ R) (hx : ∀ l : Φ → ℤ_[p], AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U 0) l → l x = 0) (h1 : ∀ i, ∃ β : Φ → ℤ_[p], Inv R (U i) β ∧ cor (U 0) (U i) β x = 1)
    (h2 : ∀ i, ∃ s, ∀ η : Φ → ℤ_[p], Inv R (U (i + 1)) η → η s = 0 → Ext R (U (i + 1)) η) : ∃ b : ℕ → Φ → ZMod p, Fam R U b ∧ AbsoluteGrothendieck.SurfaceGroupFreeCover.Fix R U b ∧ b 0 x = 1 := by
  have t := T.2.2.2.1
  have fi i j := finite_quotient_subgroupOf_of_isOpen (U i) _ (t j).2.1
  have le i : U i ≤ U 0 := le_top.trans T.2.2.1.ge
  have nR := T.1
  have nU i := (t i).1
  choose β b1 b2 using h1
  have dH i {χ : Φ → ℤ_[p]} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U i) χ) : cor (U 0) (U i) χ x = 0 := let ⟨_, a, b⟩ := u2_t (nU i) (t i).2.1 (le i) h; (b x ((t i).2.2.2 mx)).symm.trans (hx _ a)
  have z0 i {η η' : Φ → ℤ_[p]} (h : Inv R (U (i + 1)) η) (h' : Inv R (U (i + 1)) η') (e : cor (U 0) (U (i + 1)) η x = cor (U 0) (U (i + 1)) η' x) : Ext R (U (i + 1)) fun r => η r - η' r := by
    obtain ⟨s, k⟩ := h2 i
    obtain ⟨χ, a, b⟩ := k _ (Inv_linear_combination (cl_inv_sub h h') (b1 _) (-β (i + 1) s) (η s - η' s)) (by ring)
    have := (cl_cor_congr nR b mx).symm.trans (dH _ a)
    rw [u2_cc T, corestriction_sub, e, b2, sub_self, mul_zero, zero_add, mul_one] at this
    exact k _ (cl_inv_sub h h') this
  have iv i {χ : Φ → ℤ_[p]} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U i) χ) : Inv R (U i) (fun r => β i r - χ r) ∧ cor (U 0) (U i) (fun r => β i r - χ r) x = 1 := ⟨cl_inv_sub (b1 i) (u2_hi h (t i).2.2.2), by rw [corestriction_sub, b2, dH i h, sub_zero]⟩
  choose n a ha using fun i => AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Φ hP hF (U i) (t i).2.1
  choose E e1 _ e3 e4 using fun i => exists_coordinates_hom_of_freeSys p (U i) (t i).2.1 (ha i)
  obtain ⟨c, hc⟩ := exists_compatible_seq_of_compactSpace (X := fun i => Fin (n (i + 1)) → ℤ_[p]) (fun _ => .univ) (fun i => {c | ∀ r ∈ R, β (i + 1) r - E _ c.1 r = cor (U (i + 1)) (U (i + 2)) (fun r => β (i + 2) r - E _ c.2 r) r}) (fun _ => isClosed_univ) (fun i => by
    have := Fintype.ofFinite (U (i + 1) ⧸ (U (i + 2)).subgroupOf (U (i + 1)))
    simp only [Set.ofPred_forall, cor, finsum_eq_sum_of_fintype]
    exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_eq (continuous_const.sub ((e3 _ r).comp continuous_fst)) (continuous_finsetSum _ fun q _ => continuous_const.sub ((e3 _ _).comp continuous_snd))) fun j => by
      obtain ⟨F, -, f1, f2⟩ := exists_finite_descending_chain (fun i χ => AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U (i + 1)) χ) (fun i χ χ' => ∀ r ∈ R, β (i + 1) r - χ r = cor (U (i + 1)) (U (i + 2)) (fun r => β (i + 2) r - χ' r) r) (fun i χ h =>
        (z0 i (b1 _) (on_cor_inv nR (iv _ h).1) ((b2 _).trans ((iv _ h).2.symm.trans (on_cor_trans nR (le _) (t _).2.2.1 (iv _ h).1.2 mx)))).imp fun _ o => ⟨o.1, fun r m => by rw [o.2 r m, sub_sub_cancel]⟩) j _ (e1 _ 0)
      exact ⟨fun i k => F i (a _ k), fun _ _ => trivial, fun i l r m => by
        rw [← e4 _ _ (f1 i l.le) r ((t _).2.2.2 m), f2 i l r m]
        exact cl_cor_congr nR (fun r m => by rw [← e4 _ _ (f1 (i + 1) l) r ((t _).2.2.2 m)]) m⟩
  obtain ⟨L, f, g, o⟩ : ∃ L : ℕ → Φ → ℤ_[p], Fam R U L ∧ AbsoluteGrothendieck.SurfaceGroupFreeCover.Fix R U L ∧ L 0 x = 1 := by
    have k := on_cor_inv (B := U 0) nR (iv 1 (e1 _ (c 0))).1
    refine ⟨fun i => i.casesOn (cor (U 0) (U 1) fun r => β 1 r - E _ (c 0) r) fun i r => β (i + 1) r - E _ (c i) r, ⟨fun i => i.casesOn k fun i => (iv _ (e1 _ _)).1, fun i => i.casesOn (fun _ _ => rfl) fun i => (hc i).2⟩,
      fun i y => i.casesOn (cl_ext_congr (fun r m => (sub_eq_zero.2 (k.2 y (T.2.2.1.ge trivial) r m)).symm) cl_ext_zero) fun i => ?_, (iv 1 (e1 _ _)).2⟩
    have k := (iv _ (e1 _ (c i))).1
    exact z0 i (cl_inv_conj nR (fun z m => (nU _).conj_mem z m y) k) k ((corestriction_conj R _ _ k.2 y mx).trans ((on_cor_inv nR k).2 y (T.2.2.1.ge trivial) x mx))
  have zc := continuous_padicInt_toZMod p
  exact ⟨fun i r => PadicInt.toZMod (L i r), ⟨fun i => ⟨⟨zc.comp_continuousOn (f.1 i).1.1, fun y u z v => by simp only [(f.1 i).1.2 y u z v, map_add]⟩, fun y u z v => congrArg _ ((f.1 i).2 y u z v)⟩,
    fun i r m => (congrArg _ (f.2 i r m)).trans (corestriction_map _ _ (PadicInt.toZMod (p := p)).toAddMonoidHom _ r).symm⟩, fun i y => let ⟨η, u, v⟩ := g i y;
      ⟨fun z => PadicInt.toZMod (η z), ⟨zc.comp_continuousOn u.1, fun y a z b => by simp only [u.2 y a z b, map_add]⟩, fun r m => by simp only [v r m, map_sub]⟩, by simp [o]⟩
omit [T2Space Φ] hp in
theorem exists_tower_le_open [FirstCountableTopology Φ] (o : IsOpen (V : Set Φ)) : ∃ O : ℕ → Subgroup Φ, IsCofinalOpenNormalTower ⊥ O ∧ ∀ i, O (i + 1) ≤ V := by
  obtain ⟨s, hs⟩ := (nhds (1 : Φ)).exists_antitone_basis
  choose N hN using fun n => ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.inter isOpen_interior) ⟨one_mem V, mem_interior_iff_mem_nhds.2 (hs.1.mem_of_mem (i := n) trivial)⟩
  let O : ℕ → OpenNormalSubgroup Φ := Nat.rec ⟨⊤, Subgroup.normal_top⟩ fun n A => A ⊓ N n
  exact ⟨fun i => (O i).toSubgroup, ⟨inferInstance, isClosed_singleton, rfl, fun i => ⟨(O i).isNormal', (O i).isOpen, fun _ m => m.1, bot_le⟩, fun A a _ =>
    (hs.1.mem_iff.1 (a.mem_nhds (one_mem A))).elim fun n l => ⟨n + 1, fun _ m => l.2 (interior_subset (hN n m.2).2)⟩⟩, fun i _ m => (hN i m.2).1⟩
theorem exists_free_cover_of_layer (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) : ProP p U ∧ ∃ (g : ℕ) (s : AbsoluteGrothendieck.ProPSurfaceGroupDuality.Gen g 0 → U) (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ) (_ : IsTopologicalGroup Φ) (_ : CompactSpace Φ)
    (_ : T2Space Φ) (_ : TotallyDisconnectedSpace Φ) (x : _ → Φ) (pr : Φ →* U), Cvr p s x pr := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  have hP : ProP p U := fun N k _ => (Y.pro ⟨N.map U.subtype, o.isOpenMap_subtype_val _ k⟩).elim fun j w => ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
  obtain ⟨g, x, -, sf, -⟩ := exists_surface_generators_dual_basis Y o
  exact ⟨hP, g, _, surfaceGroupFreeCoverExists_holds₂ p U g (Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) Fin.elim0)) hP (isProPSurfaceGroup_surfaceSystem_top sf).2⟩
end ProPGrothendieck.SO.D
