import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.HomotopyLimit
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Stages

namespace ArtinSoluble.R
open T2 Filter Function
variable {A G : Type} [CommRing A] [Group G] {ι : Type} [Preorder ι] {P : Probing ι}

namespace Probing
variable (P) (L : ι)

abbrev Good : Type := {Q // P.good L Q}

instance : IsDirectedOrder (P.Good L) := ⟨fun a b => (P.directed a.2 b.2).elim fun Q h => ⟨⟨Q, h.1⟩, h.2⟩⟩
noncomputable instance : Inhabited (P.Good L) := ⟨⟨_, (P.exists_good L).choose_spec⟩⟩

def fil : Filter (P.Good L) := ⨅ L', 𝓟 {Q | P.good L' Q.1}

theorem fil_basis [IsDirectedOrder ι] : (P.fil L).HasBasis (fun _ => True) fun L' => {Q | P.good L' Q.1} :=
  have : Nonempty ι := ⟨L⟩
  hasBasis_iInf_principal fun a b => (exists_ge_ge a b).imp fun _ h => ⟨fun _ => P.anti h.1, fun _ => P.anti h.2⟩

instance [IsDirectedOrder ι] : (P.fil L).NeBot := (P.fil_basis L).neBot_iff.2 fun {L'} _ => by
  obtain ⟨M, h, h'⟩ := exists_ge_ge L L'
  obtain ⟨Q, hQ⟩ := P.exists_good M
  exact ⟨⟨Q, P.anti h hQ⟩, P.anti h' hQ⟩

variable {P L} {L' : ι}

@[reducible] def st (Q : P.Good L) : P.Stage := ⟨L, Q.1, Q.2⟩
theorem st_le {a b : P.Good L} (h : a ≤ b) : st a ≤ st b := ⟨le_rfl, h⟩

variable (P) in
@[reducible] def down (h : L ≤ L') : P.Good L' →o P.Good L := ⟨fun Q => ⟨Q.1, P.anti h Q.2⟩, fun _ _ h => h⟩
theorem down_le (h : L ≤ L') (a : P.Good L') : st ((P.down h).1 a) ≤ st a := ⟨h, le_rfl⟩

theorem tendsto_down (h : L ≤ L') : Tendsto (P.down h).1 (P.fil L') (P.fil L) :=
  tendsto_iInf_iInf fun _ => tendsto_principal_principal.2 fun _ h => h

theorem of_down [IsDirectedOrder ι] (h : L ≤ L') {q : P.Good L → Prop} (H : ∀ᶠ a in P.fil L', q ((P.down h).1 a)) :
    ∀ᶠ a in P.fil L, q a := by
  obtain ⟨M, -, hM⟩ := (P.fil_basis L').eventually_iff.1 H
  obtain ⟨M', l, l'⟩ := exists_ge_ge L' M
  exact (P.fil_basis L).eventually_iff.2 ⟨M', trivial, fun a ha => hM (x := ⟨a.1, P.anti l ha⟩) (P.anti l' ha)⟩

end Probing

open Probing

namespace Two
variable (N : Two A G P.Stage) (L : ι)

@[reducible] def diag : Diag A (P.Good L) where
  obj Q := N.obj (st Q)
  res h := N.res (st_le h)
  res_c _ _ := N.C.res_res _ _
  res_z _ _ := N.Z.res_res _ _

def dρ (g : G) : Diag.Hom .id (N.diag L) (N.diag L) :=
  ⟨fun Q => N.ρ (st Q) g, fun _ => N.C.res_ρ _ g, fun _ => N.Z.res_ρ _ g⟩

def diagramRestriction {L L' : ι} (h : L ≤ L') : Diag.Hom (P.down h) (N.diag L) (N.diag L') :=
  ⟨fun Q => N.res (down_le h Q), fun _ x => (N.C.res_res _ _ x).trans (N.C.res_res _ _ x).symm,
    fun _ x => (N.Z.res_res _ _ x).trans (N.Z.res_res _ _ x).symm⟩

def ρHC : Representation A G (N.diag L).HolimCochains where
  toFun g := (N.dρ L g).ho.c
  map_one' := LinearMap.ext fun _ => funext fun Q => LinearMap.congr_fun (N.C.ρ (st Q)).map_one _
  map_mul' g h := LinearMap.ext fun _ => funext fun Q => LinearMap.congr_fun ((N.C.ρ (st Q)).map_mul g h) _

def ρHZ : Representation A G (N.diag L).HolimCocycles where
  toFun g := (N.dρ L g).ho.z
  map_one' := LinearMap.ext fun _ => Diag.holimCocycles_ext (fun Q => LinearMap.congr_fun (N.Z.ρ (st Q)).map_one _)
    fun _ Q _ => LinearMap.congr_fun (N.C.ρ (st Q)).map_one _
  map_mul' g h := LinearMap.ext fun _ => Diag.holimCocycles_ext (fun Q => LinearMap.congr_fun ((N.Z.ρ (st Q)).map_mul g h) _)
    fun _ Q _ => LinearMap.congr_fun ((N.C.ρ (st Q)).map_mul g h) _

def strict : Two A G ι where
  C :=
    { obj L := ((N.diag L).germ (P.fil L)).C
      ρ L :=
        { toFun g := ((N.dρ L g).germ tendsto_id).c
          map_one' := LinearMap.ext <| (Diag.surjC _ _).forall.2 fun x =>
            congrArg (Diag.toGerm _ _).c (LinearMap.congr_fun (N.ρHC L).map_one x)
          map_mul' g h := LinearMap.ext <| (Diag.surjC _ _).forall.2 fun x =>
            congrArg (Diag.toGerm _ _).c (LinearMap.congr_fun ((N.ρHC L).map_mul g h) x) }
      res h := ((N.diagramRestriction h).germ (tendsto_down h)).c
      res_refl := (Diag.surjC _ _).forall.2 fun _ => congrArg (Diag.toGerm _ _).c (funext fun _ => N.C.res_refl _)
      res_res _ _ := (Diag.surjC _ _).forall.2 fun _ => congrArg (Diag.toGerm _ _).c (funext fun _ => N.C.res_res _ _ _)
      res_ρ _ _ := (Diag.surjC _ _).forall.2 fun _ => congrArg (Diag.toGerm _ _).c (funext fun _ => N.C.res_ρ _ _ _) }
  Z :=
    { obj L := ((N.diag L).germ (P.fil L)).Z
      ρ L :=
        { toFun g := ((N.dρ L g).germ tendsto_id).z
          map_one' := LinearMap.ext <| (Diag.toGerm_cocycle_surjective _ _).forall.2 fun x =>
            congrArg (Diag.toGerm _ _).z (LinearMap.congr_fun (N.ρHZ L).map_one x)
          map_mul' g h := LinearMap.ext <| (Diag.toGerm_cocycle_surjective _ _).forall.2 fun x =>
            congrArg (Diag.toGerm _ _).z (LinearMap.congr_fun ((N.ρHZ L).map_mul g h) x) }
      res h := ((N.diagramRestriction h).germ (tendsto_down h)).z
      res_refl := (Diag.toGerm_cocycle_surjective _ _).forall.2 fun _ => congrArg (Diag.toGerm _ _).z
        (Diag.holimCocycles_ext (fun _ => N.Z.res_refl _) fun _ _ _ => N.C.res_refl _)
      res_res _ _ := (Diag.toGerm_cocycle_surjective _ _).forall.2 fun _ => congrArg (Diag.toGerm _ _).z
        (Diag.holimCocycles_ext (fun _ => N.Z.res_res _ _ _) fun _ _ _ => N.C.res_res _ _ _)
      res_ρ _ _ := (Diag.toGerm_cocycle_surjective _ _).forall.2 fun _ => congrArg (Diag.toGerm _ _).z
        (Diag.holimCocycles_ext (fun _ => N.Z.res_ρ _ _ _) fun _ _ _ => N.C.res_ρ _ _ _) }
  d := ⟨fun L => ((N.diag L).germ (P.fil L)).d, fun _ x => (T2.Hom.comm _ x).symm,
    fun {L} g x => (((N.dρ L g).germ tendsto_id).comm x).symm⟩

def toStrict : (N.diag L).ho.Hom (N.strict.obj L) := (N.diag L).toGerm (P.fil L)

theorem surjC : Surjective (N.toStrict L).c := Diag.surjC _ _
theorem toStrict_cocycle_surjective : Surjective (N.toStrict L).z := Diag.toGerm_cocycle_surjective _ _
theorem toStrict_cochain_eq_zero_iff (c : (N.diag L).HolimCochains) : (N.toStrict L).c c = 0 ↔ ∀ᶠ a in P.fil L, c a = 0 := Diag.toGerm_cochain_eq_zero_iff _ _ c
theorem toStrict_cocycle_eq_zero_iff (z : (N.diag L).HolimCocycles) :
    (N.toStrict L).z z = 0 ↔ ∃ c : (N.diag L).HolimCochains, (∀ᶠ a in P.fil L, c a = 0) ∧ (N.diag L).d c = z := Diag.toGerm_cocycle_eq_zero_iff _ _ z

variable {N} {N' : Two A G P.Stage} (f : N.Hom N')

def Hom.diag : Diag.Hom .id (N.diag L) (N'.diag L) :=
  ⟨fun Q => f.app (st Q), fun _ x => (f.c.app_res _ x).symm, fun _ x => (f.z.app_res _ x).symm⟩

def Hom.strict : N.strict.Hom N'.strict where
  c :=
    { app L := ((f.diag L).germ (𝓕 := P.fil L) tendsto_id).c
      app_res _ := (N.surjC _).forall.2 fun _ => congrArg (N'.toStrict _).c (funext fun _ => f.c.app_res _ _)
      app_ρ _ := (N.surjC _).forall.2 fun _ => congrArg (N'.toStrict _).c (funext fun _ => f.c.app_ρ _ _) }
  z :=
    { app L := ((f.diag L).germ (𝓕 := P.fil L) tendsto_id).z
      app_res _ := (N.toStrict_cocycle_surjective _).forall.2 fun _ => congrArg (N'.toStrict _).z
        (Diag.holimCocycles_ext (fun _ => f.z.app_res _ _) fun _ _ _ => f.c.app_res _ _)
      app_ρ _ := (N.toStrict_cocycle_surjective _).forall.2 fun _ => congrArg (N'.toStrict _).z
        (Diag.holimCocycles_ext (fun _ => f.z.app_ρ _ _) fun _ _ _ => f.c.app_ρ _ _) }
  comm {L} := ((f.diag L).germ (𝓕 := P.fil L) tendsto_id).comm

end Two
end ArtinSoluble.R
