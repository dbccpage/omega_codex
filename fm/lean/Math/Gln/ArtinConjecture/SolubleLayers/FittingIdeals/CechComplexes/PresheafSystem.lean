import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Terms
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.FreeModelLifting
noncomputable section
namespace ArtinSoluble.R.Glue
open Function ArtinSoluble.Cech Cx
variable {S G ι : Type} [CommRing S] [Group G] [Preorder ι] {v : S} {p : ℕ} [Fact p.Prime]

theorem quasiIso_truncMap {C D : Cx S} {φ : Hom C D} (hC : ∀ x : C.X 0, x = 0) (hD : ∀ x : D.X 0, x = 0)
    (h : ∀ n, Bijective (φ.H n)) : (truncMap φ).IsQuasiIso := by
  have z {C : Cx S} (hC : ∀ x : C.X 0, x = 0) {x} (hx : x ∈ C.B 1) : x = 0 := by
    obtain ⟨y, rfl⟩ := hx; rw [hC y, map_zero]
  refine ⟨fun c e (e' : φ.f 1 c = 0) => ?_, fun x c e => ?_, fun y => ?_⟩
  · replace e : C.d 1 c = 0 := congrArg Subtype.val e
    exact z hC ((C.cls_eq_zero (hx := e)).1 ((h 1).1 (by simp [e'])))
  · replace e : φ.f 2 x.1 = D.d 1 c := congrArg Subtype.val e
    obtain ⟨y, hy⟩ := (C.cls_eq_zero (hx := x.2)).1 ((h 2).1 (by rw [map_zero]; exact D.cls_eq_zero.2 ⟨c, e.symm⟩))
    obtain ⟨w, hw⟩ := (h 1).2 (D.cls (c - φ.f 1 y) (by rw [map_sub, φ.comm, hy, ← e, sub_self]))
    obtain ⟨w, dw, rfl⟩ := C.cls_surj w
    have : φ.f 1 w = c - φ.f 1 y := sub_eq_zero.1 (z hD (D.cls_eq_cls.1 hw))
    exact ⟨w + y, Subtype.ext (show C.d 1 _ = _ by rw [map_add, dw, hy, zero_add]), by simp [this]⟩
  · obtain ⟨w, hw⟩ := (h 2).2 (D.cls y.1 y.2)
    obtain ⟨w, dw, rfl⟩ := C.cls_surj w
    obtain ⟨c, e⟩ := D.cls_eq_cls.1 hw
    exact ⟨⟨w, dw⟩, c, Subtype.ext (eq_add_of_sub_eq' e.symm)⟩

theorem quasiIso_res_quotient {A X Y : Two S G ι} {i : A.Hom X} {q : X.Hom Y} (hC : Sys.Exact i.c q.c) (hZ : Sys.Exact i.z q.z)
    {a b} {h : a ≤ b} (hA : (A.res h).IsQuasiIso) (hX : (X.res h).IsQuasiIso) : (Y.res h).IsQuasiIso := by
  obtain ⟨-, A2, A3⟩ := hA
  obtain ⟨X1, X2, X3⟩ := hX
  have c0 a := (hC.exact a).apply_apply_eq_zero
  have z0 a := (hZ.exact a).apply_apply_eq_zero
  refine ⟨fun c e e' => ?_, fun z c e => ?_, fun z => ?_⟩
  all_goals dsimp only at *
  · obtain ⟨x, rfl⟩ := hC.surj _ c
    obtain ⟨z, hz⟩ := (hZ.exact _ _).1 ((q.comm x).trans e)
    obtain ⟨c, hc⟩ := (hC.exact _ _).1 ((q.c.app_res h x).trans e')
    obtain ⟨s, rfl, rfl⟩ := A2 z c (hZ.inj _ (by rw [i.z.app_res, hz, i.comm, hc, X.d.app_res]))
    rw [sub_eq_zero.1 (X1 (x - i.c.app _ s) (by simp [← hz, i.comm]) (by simp [← hc, i.c.app_res])), c0]
  · obtain ⟨z, rfl⟩ := hZ.surj _ z
    obtain ⟨c, rfl⟩ := hC.surj _ c
    obtain ⟨w, hw⟩ := (hZ.exact _ (X.Z.res h z - X.d.app _ c)).1 (by simp [q.z.app_res, q.comm, e])
    obtain ⟨z', c', e⟩ := A3 w
    obtain ⟨x, e1, e2⟩ := X2 (z - i.z.app _ z') (c - i.c.app _ c') (by simp [← i.z.app_res, e, hw, i.comm]; abel)
    exact ⟨q.c.app _ x, by simp [← q.comm, e1, z0], by simp [← q.c.app_res, e2, c0]⟩
  · obtain ⟨z, rfl⟩ := hZ.surj _ z
    obtain ⟨z', c, e⟩ := X3 z
    exact ⟨q.z.app _ z', q.c.app _ c, by simp [← q.z.app_res, e, q.comm]⟩

theorem red_cech {X Y : Cube S Face} {φ : Map X Y} (h : ∀ I n, Red v ((φ.app I).f n)) (n) : Red v (φ.cech.f n) := by
  refine .mk' (fun y => Map.cech_range fun _ => (h _ _).surj _) (fun y => cech_ext fun k => by simp [(h _ _).kill]) fun x e => ?_
  choose y hy using fun k => ((h _ _).ker (cechEquiv X n x k)).1 (by rw [← cechEquiv_cech, e]; simp)
  exact ⟨(cechEquiv X n).symm y, cech_ext (by simp [hy])⟩

theorem isRed_trunc {C D : Cx S} {φ : Hom C D} (h : ∀ n, Red v (φ.f n)) (tf : ∀ n (x : C.X n), v • x = 0 → x = 0)
    (h3 : ∀ x, C.d 3 x = 0 → ∃ y, C.d 2 y = x) : (truncMap φ).IsRed v := by
  refine ⟨tf 1, fun x e => Subtype.ext (tf 2 _ (congrArg Subtype.val e)), (h 1).surj, fun z => ?_, (h 1).ker, fun x => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := (h 2).surj z.1
    obtain ⟨w, hw⟩ := ((h 3).ker (C.d 2 x)).1 (by rw [← φ.comm, hx]; exact z.2)
    obtain ⟨y, rfl⟩ := h3 w (tf _ _ (by rw [← map_smul, hw, C.dd]))
    exact ⟨⟨x - v • y, by simp [← hw]⟩, Subtype.ext (show φ.f 2 (x - v • y) = _ by simp [hx, (h 2).kill])⟩
  · obtain ⟨y, hy⟩ := ((h 2).ker x.1).1 (congrArg Subtype.val e)
    exact ⟨⟨y, tf _ _ (by rw [← map_smul, hy]; exact x.2)⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩; exact Subtype.ext (((h 2).ker _).2 ⟨y.1, rfl⟩)

theorem lift_invariants {H : Type} [Group H] {N : Subgroup H} [N.Normal] [N.FiniteIndex] (hΥ : IsPGroup p (H ⧸ N))
    (hS : RingHyp p v) {C B B' : Cx S} (r : Hom B C) (φ : Hom B B') (ρ : ∀ n, Representation S H (C.X n))
    (hρ : ∀ n g x, C.d n (ρ n g x) = ρ _ g (C.d n x)) (ind : ∀ n, Ind v N (ρ n)) (desc : ∀ n, Desc (ρ n) (r.f n))
    (fix : ∀ n g x, ρ n g (r.f n x) = r.f n x) (red : ∀ n, Red v (φ.f n))
    {short : Prop} (hM : HasModel v short B') (ρZ : Representation S H (trunc C).Z) (hZ : ∀ g x, (ρZ g x).1 = ρ 2 g x.1) :
    (∀ x, C.d 3 x = 0 → ∃ y, C.d 2 y = x) ∧ InducedMod p N ρZ ∧ ∃ P : (trunc C).Res,
      Module.Free S P.P0 ∧ Module.Free S P.P1 ∧ Module.Free S P.P2 ∧ Module.Finite S P.P1 ∧ Module.Finite S P.P2 ∧
        (short → Subsingleton P.P0) := by
  have := Fintype.ofFinite (H ⧸ N)
  obtain ⟨σ, hσ⟩ : ∃ σ : ∀ n, Representation S (H ⧸ N) (C.X n), ∀ n g, ρ n g = σ n g :=
    ⟨fun n => QuotientGroup.lift N (ρ n) fun g hg => LinearMap.ext ((ind n).fix g hg), fun _ _ => rfl⟩
  simp only [hσ] at hρ fix hZ
  replace hρ n := QuotientGroup.forall_mk (C := fun g => ∀ x, C.d n (σ n g x) = σ _ g (C.d n x)).2 (hρ n)
  replace fix n := QuotientGroup.forall_mk (C := fun g => ∀ x, σ n g (r.f n x) = r.f n x).2 (fix n)
  have θ n : ∃ θ : C.X n →ₗ[S] C.X n, ∀ x, ∑ g, σ n g (θ (σ n g⁻¹ x)) = x := by simpa [hσ] using (ind n).out
  choose ν hν using fun n => T2.exists_factor (desc n).inj (σ n).norm fun x => (desc n).inv _ (by simp [hσ])
  refine lift_model hΥ hS.dvd hS.nice (φ.comp ⟨ν, fun n x => (desc _).inj (by
    rw [← r.comm, hν, hν, map_norm _ (hρ n)])⟩) σ hρ (fun n => (ind n).nice) θ
    (fun n => (red n).surj.comp fun y => ?_) (fun n x => ((red n).ker (ν n x)).trans ⟨?_, ?_⟩) hM ρZ hZ
  · obtain ⟨θ, hθ⟩ := θ n
    exact ⟨θ (r.f n y), (desc n).inj (by simpa [hν, norm_apply, fix] using hθ (r.f n y))⟩
  · exact fun ⟨y, e⟩ => ⟨r.f n y, by rw [← map_smul, e, hν]⟩
  · rintro ⟨y, e⟩
    obtain ⟨y, rfl⟩ := (desc n).inv y fun g => sub_eq_zero.1 ((ind n).nice.tf _ (by
      rw [smul_sub, ← map_smul, e, hσ]; simp))
    exact ⟨y, (desc n).inj (by rw [map_smul, e, hν])⟩

theorem exists_matrix {N : T2 S} (P : N.Res) [Subsingleton P.P0] [Module.Free S P.P1] [Module.Free S P.P2]
    [Module.Finite S P.P1] [Module.Finite S P.P2] : ∃ (n1 n2 : ℕ) (d : (Fin n1 → S) →ₗ[S] Fin n2 → S)
      (f : T2.Hom { C := Fin n1 → S, Z := Fin n2 → S, d := d } N), f.IsQuasiIso := by
  have e1 := ((Module.Free.chooseBasis S P.P1).reindex (Fintype.equivFin _)).equivFun.symm
  have e2 := ((Module.Free.chooseBasis S P.P2).reindex (Fintype.equivFin _)).equivFun.symm
  refine ⟨_, _, e2.symm.toLinearMap ∘ₗ P.d1 ∘ₗ e1.toLinearMap, ⟨P.a1 ∘ₗ e1.toLinearMap, P.a2 ∘ₗ e2.toLinearMap,
    by simp [P.comm]⟩, fun c e e' => ?_, fun z c e => ?_, fun z => ?_⟩
  · obtain ⟨y, hy⟩ := P.ex1 (e1 c) (by simpa using e) e'
    simpa [Subsingleton.elim y 0] using hy.symm
  · obtain ⟨y, e, e'⟩ := P.ex2 (e2 z) c e
    exact ⟨e1.symm y, by simp [e], by simp [e']⟩
  · obtain ⟨x, c, e⟩ := P.surj z
    exact ⟨e2.symm x, c, by simp [e]⟩

namespace CubeSys
variable {X Y Z : CubeSys S G ι} {a b : ι} {h : b ≤ a} {B N : Subgroup G}

variable (X v h B N) in
structure Over : Prop where
  ind : ∀ I n, Ind v (N.subgroupOf B) fun g => ((X.map (le_refl a) g.1).app I).f n
  desc : ∀ I n, Desc (fun g : B => ((X.map (le_refl a) g.1).app I).f n) (((X.map h 1).app I).f n)
  fix : ∀ g ∈ B, ∀ I n x, ((X.map (le_refl b) g).app I).f n x = x

theorem Over.fix' (H : X.Over v h B N) (g : B) (I n x) :
    ((X.map le_rfl g.1).app I).f n (((X.map h 1).app I).f n x) = ((X.map h 1).app I).f n x := by
  conv_rhs => rw [← H.fix g g.2 I n x]
  simp [X.map_map]

theorem Over.quotient (hX : X.Over v h B N) (hY : Y.Over v h B N) {i : X.Hom Y} {q : Y.Hom Z}
    (ses : ∀ a I, ShortExactComplexes ((i.app a).app I) ((q.app a).app I))
    (sp : ∀ I n, ∃ r : ((Y.obj a).obj I).X n →ₗ[S] ((X.obj a).obj I).X n, (∀ x, r (((i.app a).app I).f n x) = x) ∧
      ∀ g ∈ B, ∀ x, r (((Y.map le_rfl g).app I).f n x) = ((X.map le_rfl g).app I).f n (r x)) : Z.Over v h B N := by
  have sec I n : ∃ s : ((Z.obj a).obj I).X n →ₗ[S] ((Y.obj a).obj I).X n, (∀ x, ((q.app a).app I).f n (s x) = x) ∧
      ∀ (g : B) x, s (((Z.map le_rfl g.1).app I).f n x) = ((Y.map le_rfl g.1).app I).f n (s x) := by
    obtain ⟨r, e, e'⟩ := sp I n
    have su := (ses a I).surj n
    obtain ⟨s, hs⟩ : ∃ s : _ →ₗ[S] _, ∀ x, s (((q.app a).app I).f n x) = x - ((i.app a).app I).f n (r x) :=
      ⟨Submodule.liftQ _ (.id - ((i.app a).app I).f n ∘ₗ r) (fun x hx => by
        obtain ⟨y, rfl⟩ := ((ses a I).exact n x).1 hx; simp [e]) ∘ₗ (LinearMap.quotKerEquivOfSurjective _ su).symm.toLinearMap, by simp⟩
    exact ⟨s, su.forall.2 (by simp [hs, ((ses a I).exact n).apply_apply_eq_zero]),
      fun g => su.forall.2 (by simp [q.nat, hs, e', i.nat])⟩
  choose s e e' using sec
  refine ⟨fun I n => (hY.ind I n).retract (s I n) _ (e I n) (e' I n) fun g x => (q.nat ..).symm,
    fun I n => ⟨(injective_iff_map_eq_zero _).2 (((ses b I).surj n).forall.2 fun y hy => ?_), fun z hz => ?_⟩,
    fun g hg I n => ((ses b I).surj n).forall.2 fun y => by rw [q.nat, hY.fix g hg]⟩
  · rw [q.nat] at hy
    obtain ⟨x, hx⟩ := ((ses a I).exact n _).1 hy
    obtain ⟨x, rfl⟩ := (hX.desc I n).inv x fun g => (ses a I).inj n (by rw [← i.nat, hx, hY.fix'])
    exact ((ses b I).exact n _).2 ⟨x, (hY.desc I n).inj (by rw [i.nat, hx])⟩
  · obtain ⟨y, hy⟩ := (hY.desc I n).inv (s I n z) fun g => by rw [← e', hz]
    exact ⟨((q.app b).app I).f n y, by rw [q.nat, hy, e]⟩

theorem Over.ind_cech (H : X.Over v h B N) (n) : Ind v (N.subgroupOf B) fun g => (X.map (le_refl a) g.1).cech.f n :=
  (Ind.pi fun k : Idx n => H.ind k.face k.deg).retract (cechEquiv _ n).toLinearMap (cechEquiv _ n).symm.toLinearMap
    (by simp) (fun g x => by ext; simp) fun g x => cech_ext (by simp)

theorem Over.desc_cech (H : X.Over v h B N) (n) :
    Desc (fun g : B => (X.map (le_refl a) g.1).cech.f n) ((X.map h 1).cech.f n) :=
  ⟨Map.cech_injective (fun I n => (H.desc I n).inj) n, fun x hx => Map.cech_range fun k =>
    (H.desc _ _).inv _ fun g => by rw [← cechEquiv_cech, hx]⟩

theorem exact_two {i : X.Hom Y} {q : Y.Hom Z} (ses : ∀ a I, ShortExactComplexes ((i.app a).app I) ((q.app a).app I))
    (h3 : ∀ a x, (cech (X.obj a)).d 3 x = 0 → ∃ y, (cech (X.obj a)).d 2 y = x) :
    Sys.Exact i.two.c q.two.c ∧ Sys.Exact i.two.z q.two.z := by
  have E a := cech_shortExact (ses a)
  refine ⟨⟨fun a => (E a).inj 1, fun a => (E a).exact 1, fun a => (E a).surj 1⟩,
    fun a x y e => Subtype.ext ((E a).inj 2 (congrArg Subtype.val e)), fun a y => ⟨fun e => ?_, ?_⟩, fun a z => ?_⟩
  · obtain ⟨x, hx⟩ := ((E a).exact 2 y.1).1 (congrArg Subtype.val e)
    exact ⟨⟨x, (E a).inj 3 (by rw [← Cx.Hom.comm, hx, map_zero]; exact y.2)⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩; exact Subtype.ext (((E a).exact 2).apply_apply_eq_zero x.1)
  · obtain ⟨y, x, e, e'⟩ := (E a).lift z.2
    obtain ⟨x, rfl⟩ := h3 a x ((E a).closed e')
    exact ⟨⟨y - (i.app a).cech.f 2 x, by rw [LinearMap.mem_ker, map_sub, Cx.Hom.comm, e', sub_self]⟩,
      Subtype.ext ((map_sub ((q.app a).cech.f 2) _ _).trans (by rw [e, ((E a).exact 2).apply_apply_eq_zero, sub_zero]))⟩

end CubeSys

theorem red_coker {C D C' D' : Cx S} {φ : Hom C D} {φ' : Hom C' D'} {α : Hom C C'} {β : Hom D D'}
    (h : ∀ n x, β.f n (φ.f n x) = φ'.f n (α.f n x)) {n} (hα : Surjective (α.f n)) (hβ : Red v (β.f n)) :
    Red v ((cokerMap α β h).f n) := by
  refine .mk' ((toCoker_surj φ' n).forall.2 (hβ.surj.forall.2 fun x => ⟨(toCoker φ).f n x, rfl⟩))
    ((toCoker_surj φ' n).forall.2 fun x => by rw [← map_smul, hβ.kill, map_zero]) ((toCoker_surj φ n).forall.2 fun x e => ?_)
  obtain ⟨c, hc⟩ := (toCoker_exact φ' n (β.f n x)).1 e
  obtain ⟨c, rfl⟩ := hα c
  obtain ⟨y, hy⟩ := (hβ.ker (x - φ.f n c)).1 (by simp [h, hc])
  exact ⟨(toCoker φ).f n y, by rw [← map_smul, hy, map_sub, (toCoker_exact φ n).apply_apply_eq_zero, sub_zero]⟩

end ArtinSoluble.R.Glue
