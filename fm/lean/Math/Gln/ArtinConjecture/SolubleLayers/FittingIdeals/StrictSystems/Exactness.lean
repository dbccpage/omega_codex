import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.BarResolution

namespace ArtinSoluble.R
open T2 Filter Function Probing
variable {A G : Type} [CommRing A] [Group G] {p : ℕ} [Fact p.Prime] {F : Frame G} [IsDirectedOrder F.ι] {P : Probing F.ι}
  {N N' N'' : Two A G P.Stage}

namespace Two.Raw
variable (hN : N.Raw p)
include hN

theorem isQis (L) : (N.diag L).IsQuasiIsoDiagram := fun _ _ h => hN.qis (st_le h) rfl

theorem quasiIso_toStrict (L) : (N.toStrict L).IsQuasiIso := (hN.isQis L).toGerm _

theorem injective (hN' : N'.Raw p) {L L'} (h : L ≤ L') (f : Diag.Hom (P.down h) (N.diag L) (N'.diag L'))
    (hc : ∀ a, Injective (f.app a).c) (hz : ∀ a, Injective (f.app a).z) :
    (∀ c, (N'.toStrict L').c (f.ho.c c) = 0 → (N.toStrict L).c c = 0) ∧
      ∀ z, (N'.toStrict L').z (f.ho.z z) = 0 → (N.toStrict L).z z = 0 := by
  have H (c : (N.diag L).HolimCochains) (e : ∀ᶠ a in P.fil L', f.ho.c c a = 0) : ∀ᶠ a in P.fil L, c a = 0 :=
    of_down h (e.mono fun a e => (map_eq_zero_iff _ (hc a)).1 e)
  refine ⟨fun c e => (N.toStrict_cochain_eq_zero_iff L c).2 (H c ((N'.toStrict_cochain_eq_zero_iff _ _).1 e)), fun z e => ?_⟩
  obtain ⟨n, hn, e⟩ := (N'.toStrict_cocycle_eq_zero_iff _ _).1 e
  obtain ⟨o, ho⟩ := hn.exists
  obtain ⟨c, rfl, c0⟩ := (hN.isQis L).mid ((P.down h).1 o) (z := z) <| (map_eq_zero_iff _ (hz o)).1 <|
    (congrArg (·.1.1 o) e).symm.trans (by simp [ho])
  obtain rfl : n = f.ho.c c := sub_eq_zero.1 <| (hN'.isQis L').inj o
    (by rw [map_sub, e]; exact sub_eq_zero.2 (f.ho.comm c))
    (show n o - (f.app o).c (c _) = 0 by rw [ho, c0]; simp)
  exact (N.toStrict_cocycle_eq_zero_iff _ _).2 ⟨c, H c hn, rfl⟩

theorem tf (L) : IsAddTorsionFree (N.strict.C.obj L) ∧ IsAddTorsionFree (N.strict.Z.obj L) := by
  have key (n : ℕ) (hn : n ≠ 0) := hN.injective hN (le_refl L)
    ⟨fun a => ⟨n • .id, n • .id, fun x => (map_nsmul (N.d.app (st a)) n x).symm⟩, fun _ x => map_nsmul _ n x, fun _ x => map_nsmul _ n x⟩
    (fun a => (hN.C.tf (st a)).1 hn) fun a => (hN.Z.tf (st a)).1 hn
  exact ⟨⟨fun n hn => (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := N.strict.C.obj L) n)).2 ((N.surjC L).forall.2 (key n hn).1)⟩,
    ⟨fun n hn => (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := N.strict.Z.obj L) n)).2 ((N.toStrict_cocycle_surjective L).forall.2 (key n hn).2)⟩⟩

theorem lift (hN' : N'.Raw p) {L L'} {m} (f : Diag.Hom m (N.diag L) (N'.diag L')) (o) (w : (N'.diag L').HolimCocycles)
    (h : ∃ z, (f.app o).z z = w.1.1 o) : ∃ z c, c o = 0 ∧ f.ho.z z + (N'.diag L').d c = w := by
  obtain ⟨z₀, h⟩ := h
  obtain ⟨z, rfl⟩ := (hN.isQis L).surj _ z₀
  obtain ⟨c, hc, c0⟩ := (hN'.isQis L').mid o (z := w - f.ho.z z) (sub_eq_zero.2 h.symm)
  exact ⟨z, c, c0, by rw [hc, add_sub_cancel]⟩

theorem exists_restriction_cochain_of_invariant {B L} (h : B ≤ L) (b : F.Bot B L) (x) (hx : ∀ g ∈ F.grp B, N.ρHC L g x = x) :
    ∃ y, (N.diagramRestriction h).ho.c y = x := by
  classical
  choose y hy using fun a : P.Good L => hN.C.inv h a.2 b (x a) fun g hg => congrFun (hx g hg) a
  exact ⟨fun a => if k : P.good L a.1 then y ⟨a.1, k⟩ else 0,
    funext fun a => (congrArg (N.C.res (down_le h a)) (dif_pos a.2)).trans (hy a)⟩

theorem exists_restriction_cocycle_of_invariant {B L} (h : B ≤ L) (b : F.Bot B L) (x) (hx : ∀ g ∈ F.grp B, N.ρHZ L g x = x) :
    ∃ y, (N.diagramRestriction h).ho.z y = x := by
  have o : P.Good L := default
  obtain ⟨z, c, c0, rfl⟩ := hN.lift hN (N.diagramRestriction h) o x (hN.Z.inv h o.2 b _ fun g hg => congrArg (·.1.1 o) (hx g hg))
  obtain ⟨y, rfl⟩ := hN.exists_restriction_cochain_of_invariant h b c fun g hg => by
    have e : N.ρHZ L g ((N.diagramRestriction h).ho.z z) = (N.diagramRestriction h).ho.z z := Diag.holimCocycles_ext
      (fun a => (N.Z.res_ρ (down_le h a) g _).symm.trans (congrArg _ (hN.Z.fix _ g hg _)))
      fun _ a _ => (N.C.res_ρ (down_le h a) g _).symm.trans (congrArg _ (hN.C.fix _ g hg _))
    have := hx g hg
    rw [map_add, e, add_right_inj] at this
    exact sub_eq_zero.1 <| (hN.isQis L).inj o
      (by rw [map_sub, sub_eq_zero]; exact ((N.dρ L g).ho.comm c).symm.trans this)
      (show N.C.ρ _ g (c o) - c o = 0 by simp [c0])
  exact ⟨z + (N.diag B).d y, by rw [map_add]; exact congrArg _ ((N.diagramRestriction h).ho.comm y)⟩

theorem ind (hF : F.Ok p) {B L} (b : F.Bot B L) :
    InducedMod p ((F.grp L).subgroupOf (F.grp B)) ((N.strict.C.ρ L).comp (F.grp B).subtype) ∧
    InducedMod p ((F.grp L).subgroupOf (F.grp B)) ((N.strict.Z.ρ L).comp (F.grp B).subtype) := by
  have := hF.normal; have := hF.finite
  let U := (F.grp L).subgroupOf (F.grp B)
  have := Fintype.ofFinite (F.grp B ⧸ U)
  choose θ hθ using fun a : P.Good L => (hN.indC (st a) b).out
  let Θ : (N.diag L).HolimCochains →+ (N.diag L).HolimCochains := .mk' (fun c a => θ a (c a)) fun _ _ => funext fun _ => map_add _ _ _
  have hΘ x : ∑ q : F.grp B ⧸ U, N.ρHC L q.out (Θ (N.ρHC L q.out⁻¹ x)) = x :=
    funext fun a => by rw [Finset.sum_apply, ← hθ a (x a), finsum_eq_sum_of_fintype]; rfl
  have hC : Induced U ((N.ρHC L).comp (F.grp B).subtype) :=
    ⟨fun g hg x => funext fun a => hN.C.fix (st a) g hg _, Θ, fun x => by rw [finsum_eq_sum_of_fintype]; exact hΘ x⟩
  let ρ (𝓕) : Representation A G ((N.diag L).null 𝓕) := (N.ρHC L).subrepresentation _ fun g c hc =>
    Eventually.mono hc fun a e => (congrArg (N.C.ρ _ g) e).trans (map_zero _)
  have h0 𝓕 : InducedMod p U ((ρ 𝓕).comp (F.grp B).subtype) := Induced.mod
    ⟨fun g hg x => Subtype.ext (hC.fix g hg x.1),
      .mk' (fun c => ⟨Θ c, Eventually.mono c.2 fun a e => (congrArg (θ a) e).trans (map_zero _)⟩)
        fun _ _ => Subtype.ext (map_add Θ _ _),
      fun x => Subtype.ext (by rw [finsum_eq_sum_of_fintype, Submodule.coe_sum]; exact hΘ x)⟩
  have tf {M : Type} [AddCommGroup M] (h : IsAddTorsionFree M) (x : M) (e : p • x = 0) : x = 0 :=
    h.1 (Fact.out : p.Prime).ne_zero (e.trans (smul_zero p).symm)
  have inj 𝓕 [NeBot 𝓕] : Injective ((N.diag L).d ∘ₗ ((N.diag L).null 𝓕).subtype) :=
    (injective_iff_map_eq_zero _).2 fun c e => Subtype.ext ((Eventually.exists c.2).elim fun o => (hN.isQis L).inj o e)
  have o : P.Good L := default
  have hZ : InducedMod p U ((N.ρHZ L).comp (F.grp B).subtype) := by
    refine ((h0 (pure o)).iff_of_exact ((N.diag L).d ∘ₗ Submodule.subtype _) ((N.diag L).π o).z ?_ ?_ (inj _) ?_
      ((hN.isQis L).surj o) (tf (hN.Z.tf _)) ?_).2 (hN.indZ (st o) b)
    · exact fun g x => ((N.dρ L g).ho.comm x.1).symm
    · exact fun _ _ => rfl
    · refine fun z => ⟨fun e => ((hN.isQis L).mid o e).elim fun c h => ⟨⟨c, h.2⟩, h.1⟩, ?_⟩
      rintro ⟨⟨c, hc : c o = 0⟩, rfl⟩
      exact (congrArg (N.d.app _) hc).trans (map_zero _)
    · exact fun g hg x => Diag.holimCocycles_ext (fun a => hN.Z.fix (st a) g hg _) fun _ a _ => hN.C.fix (st a) g hg _
  constructor
  · refine ((h0 (P.fil L)).iff_of_exact (Submodule.subtype _) (N.toStrict L).c ?_ ?_ Subtype.val_injective
      (LinearMap.exact_subtype_mkQ _) (N.surjC L) (tf (hN.tf L).1) hC.fix).1 hC.mod <;> exact fun _ _ => rfl
  · refine ((h0 (P.fil L)).iff_of_exact ((N.diag L).d ∘ₗ Submodule.subtype _) (N.toStrict L).z ?_ ?_ (inj _) ?_
      (N.toStrict_cocycle_surjective L) (tf (hN.tf L).2) hZ.fix).1 hZ
    · exact fun g x => ((N.dρ L g).ho.comm x.1).symm
    · exact fun _ _ => rfl
    · exact fun z => (N.toStrict_cocycle_eq_zero_iff L z).trans ⟨fun ⟨c, h, e⟩ => ⟨⟨c, h⟩, e⟩, fun ⟨c, e⟩ => ⟨c, c.2, e⟩⟩

theorem nice (hF : F.Ok p) : N.strict.C.Nice p F ∧ N.strict.Z.Nice p F := by
  have fC L g (hg : g ∈ F.grp L) x : N.ρHC L g x = x := funext fun a => hN.C.fix (st a) g hg _
  have fZ L g (hg : g ∈ F.grp L) x : N.ρHZ L g x = x :=
    Diag.holimCocycles_ext (fun a => hN.Z.fix (st a) g hg _) fun _ a _ => hN.C.fix (st a) g hg _
  have inj {B L} (h : B ≤ L) (b : F.Bot B L) :=
    hN.injective hN h (N.diagramRestriction h) (fun a => hN.C.inj h a.2 b) fun a => hN.Z.inj h a.2 b
  have nm (B L : F.ι) [Fintype (F.grp B ⧸ (F.grp L).subgroupOf (F.grp B))] {M : Type} [AddCommGroup M] [Module A M]
      (ρ : Representation A G M) (h : ∀ g ∈ F.grp L, ∀ x, ρ g x = x) x g (hg : g ∈ F.grp B) :
      ρ g (∑ q : F.grp B ⧸ (F.grp L).subgroupOf (F.grp B), ρ q.out x) =
        ∑ q : F.grp B ⧸ (F.grp L).subgroupOf (F.grp B), ρ q.out x := by
    lift g to F.grp B using hg
    rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((F.grp L).subgroupOf (F.grp B)) (g * q.out)
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, hn]
    simp [h n.1.1 n.2]
  refine ⟨⟨fun L => (hN.tf L).1, fun L g hg => (N.surjC L).forall.2 fun x => congrArg (N.toStrict L).c (fC L g hg x),
      fun h b => (injective_iff_map_eq_zero _).2 ((N.surjC _).forall.2 (inj h b).1),
      fun {B L} h b _ => (N.surjC L).forall.2 fun x => ?_, fun b => (hN.ind hF b).1⟩,
    fun L => (hN.tf L).2, fun L g hg => (N.toStrict_cocycle_surjective L).forall.2 fun x => congrArg (N.toStrict L).z (fZ L g hg x),
      fun h b => (injective_iff_map_eq_zero _).2 ((N.toStrict_cocycle_surjective _).forall.2 (inj h b).2),
      fun {B L} h b _ => (N.toStrict_cocycle_surjective L).forall.2 fun x => ?_, fun b => (hN.ind hF b).2⟩
  · obtain ⟨y, hy⟩ := hN.exists_restriction_cochain_of_invariant h b _ (nm B L _ (fC L) x)
    exact ⟨(N.toStrict B).c y, (congrArg (N.toStrict L).c hy).trans (map_sum _ _ _)⟩
  · obtain ⟨y, hy⟩ := hN.exists_restriction_cocycle_of_invariant h b _ (nm B L _ (fZ L) x)
    exact ⟨(N.toStrict B).z y, (congrArg (N.toStrict L).z hy).trans (map_sum _ _ _)⟩

theorem exact (hN' : N'.Raw p) (hN'' : N''.Raw p) {f : N.Hom N'} {g : N'.Hom N''} (hC : Sys.Exact f.c g.c)
    (hZ : Sys.Exact f.z g.z) (L) :
    (Fn.C A).MapsToShortExact (f.strict.app L) (g.strict.app L) ∧ (Fn.Z A).MapsToShortExact (f.strict.app L) (g.strict.app L) := by
  have inj := hN.injective hN' (le_refl L) (f.diag L) (fun _ => hC.inj _) fun _ => hZ.inj _
  have o : P.Good L := default
  have sC (c : (N''.diag L).HolimCochains) : ∃ x, (g.diag L).ho.c x = c ∧ ∀ a, c a = 0 → x a = 0 := by
    have (a : P.Good L) : ∃ x, g.c.app _ x = c a ∧ (c a = 0 → x = 0) := by
      by_cases h : c a = 0
      exacts [⟨0, by simp [h]⟩, (hC.surj _ (c a)).imp fun _ e => ⟨e, fun k => (h k).elim⟩]
    choose x h h' using this
    exact ⟨x, funext h, h'⟩
  have mC c (h : (g.diag L).ho.c c = 0) : ∃ x, (f.diag L).ho.c x = c := by
    choose x h using fun a => (hC.exact _ (c a)).1 (congrFun h a)
    exact ⟨x, funext h⟩
  have zC c : (g.diag L).ho.c ((f.diag L).ho.c c) = 0 := funext fun a => (hC.exact _).apply_apply_eq_zero _
  have zZ z : (g.diag L).ho.z ((f.diag L).ho.z z) = 0 :=
    Diag.holimCocycles_ext (fun a => (hZ.exact _).apply_apply_eq_zero _) fun _ a _ => (hC.exact _).apply_apply_eq_zero _
  have mZ w (h : (g.diag L).ho.z w = 0) : ∃ x, (f.diag L).ho.z x = w := by
    obtain ⟨z, c, c0, rfl⟩ := hN.lift hN' (f.diag L) o w ((hZ.exact _ _).1 (congrArg (·.1.1 o) h))
    rw [map_add, zZ, zero_add] at h
    obtain ⟨y, rfl⟩ := mC c ((hN''.isQis L).inj o (((g.diag L).ho.comm c).symm.trans h)
      ((congrArg (g.c.app _) c0).trans (map_zero _)))
    exact ⟨z + (N.diag L).d y, by rw [map_add]; exact congrArg _ ((f.diag L).ho.comm y)⟩
  refine ⟨⟨(injective_iff_map_eq_zero _).2 ((N.surjC L).forall.2 inj.1), .of_comp_of_mem_range
      (funext <| (N.surjC L).forall.2 fun c => congrArg (N''.toStrict L).c (zC c)) ((N'.surjC L).forall.2 fun c h => ?_),
      (N''.surjC L).forall.2 fun c => ?_⟩,
    (injective_iff_map_eq_zero _).2 ((N.toStrict_cocycle_surjective L).forall.2 inj.2), .of_comp_of_mem_range
      (funext <| (N.toStrict_cocycle_surjective L).forall.2 fun c => congrArg (N''.toStrict L).z (zZ c)) ((N'.toStrict_cocycle_surjective L).forall.2 fun w h => ?_),
      (N''.toStrict_cocycle_surjective L).forall.2 fun w => ?_⟩
  · obtain ⟨n, hn, n0⟩ := sC ((g.diag L).ho.c c)
    obtain ⟨x, hx⟩ := mC (c - n) (by rw [map_sub, hn, sub_self])
    refine ⟨(N.toStrict L).c x, (congrArg (N'.toStrict L).c hx).trans ?_⟩
    rw [map_sub, (N'.toStrict_cochain_eq_zero_iff L n).2 (((N''.toStrict_cochain_eq_zero_iff L ((g.diag L).ho.c c)).1 h).mono n0), sub_zero]
  · obtain ⟨x, rfl, -⟩ := sC c
    exact ⟨(N'.toStrict L).c x, rfl⟩
  · obtain ⟨c, hc, e⟩ := (N''.toStrict_cocycle_eq_zero_iff L ((g.diag L).ho.z w)).1 h
    obtain ⟨n, rfl, n0⟩ := sC c
    obtain ⟨x, hx⟩ := mZ (w - (N'.diag L).d n) (by rw [map_sub, ← e]; exact sub_eq_zero.2 ((g.diag L).ho.comm n).symm)
    refine ⟨(N.toStrict L).z x, (congrArg (N'.toStrict L).z hx).trans ?_⟩
    rw [map_sub, (N'.toStrict_cocycle_eq_zero_iff L ((N'.diag L).d n)).2 ⟨n, hc.mono n0, rfl⟩, sub_zero]
  · obtain ⟨z, c, -, rfl⟩ := hN'.lift hN'' (g.diag L) o w (hZ.surj _ _)
    obtain ⟨y, rfl, -⟩ := sC c
    exact ⟨(N'.toStrict L).z (z + (N'.diag L).d y), congrArg (N''.toStrict L).z
      ((map_add (g.diag L).ho.z _ _).trans (congrArg _ ((g.diag L).ho.comm y)))⟩

end Two.Raw
end ArtinSoluble.R
