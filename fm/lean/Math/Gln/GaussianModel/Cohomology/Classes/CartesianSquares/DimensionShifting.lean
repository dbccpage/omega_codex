import Gln.GaussianModel.Cohomology.Classes.Sheaf.Defs
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Acyclic
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

namespace RamanujanBound.Variety
open CategoryTheory Function Tor

variable {k : Type} [Field k] {W X Y : Variety k} {K L V : X.Mod} {u : K ⟶ L} {v : L ⟶ V} {S : Set X.Point} {U : Set Y.Point}

structure Tor.Near (S : Set X.Point) (u : K ⟶ L) (v : L ⟶ V) : Prop where
  inj : X.InjOn S u.hom
  exact : Exact u.hom v.hom
  surj : Surjective v.hom

theorem Tor.Short.near (s : Short u v) : Near .univ u v := ⟨.of_injective s.inj, s.exact, s.surj⟩

theorem Tor.Near.short (s : Near S u v) : Short (L.incl u.hom.range) v :=
  ⟨Subtype.val_injective, fun m => (s.exact m).trans (by simp), s.surj⟩

theorem Mod.disjoint_univ_supp (V : X.Mod) : Disjoint .univ (X.supp V) ↔ X.Null V := by rw [V.null_iff, Set.univ_disjoint]

namespace RightExact
variable {T : X.RightExact Y}

theorem tor_iterate (T : X.RightExact Y) (i : ℕ) : ∀ (n : ℕ) (V : X.Mod), T.tor V (i + n + 1) = T.tor (syz^[n] V) (i + 1)
  | 0, _ => rfl
  | n + 1, V => (T.tor_add_two V (i + n)).trans (tor_iterate T i n _)

theorem acyclic_iff_injOn : T.Acyclic U V ↔ ∀ i, Y.InjOn U (T.map (toCover (syz^[i] V))).hom :=
  forall_congr' fun i => by rw [← disjoint_first, ← T.tor_iterate 0, zero_add]

theorem injOn_map_incl (i : X.InjOn S u.hom) (m : Set.MapsTo T.pt U S) :
    Y.InjOn U (T.map (L.incl u.hom.range)).hom ↔ Y.InjOn U (T.map u).hom := by
  have e : (T.map u).hom = (T.map (L.incl u.hom.range)).hom ∘ₗ (T.map (Mod.toImage u)).hom :=
    congr($(T.map_comp (Mod.toImage u) (L.incl u.hom.range)).hom)
  have x : Exact (K.incl u.hom.ker).hom (Mod.toImage u).hom := fun m => ⟨fun h => ⟨⟨m, congr(($h).1)⟩, rfl⟩, fun ⟨n, h⟩ => h ▸ Subtype.ext n.2⟩
  have j : Y.InjOn U (T.map (Mod.toImage u)).hom := (ExactOn.of_exact (T.exact x (Mod.toImage_surjective u))).inj <|
    Set.disjoint_left.2 fun y h s => Set.disjoint_left.1 (injOn_iff_disjoint.1 i) (m h) (T.supp _ s)
  rw [e]
  exact ⟨fun h => h.comp j, fun h => h.of_comp_right (.of_surjective (T.surj (Mod.toImage_surjective u)))⟩

namespace Acyclic

theorem first_iff (h : T.Acyclic U L) (s : Near S u v) (m : Set.MapsTo T.pt U S := by exact Set.mapsTo_univ _ _) :
    Disjoint U (Y.supp (T.tor V 1)) ↔ Y.InjOn U (T.map u).hom :=
  (h.like_ker s.short).disjoint_iff.trans (injOn_iff_disjoint.symm.trans (injOn_map_incl s.inj m))

theorem shift_iff (h : T.Acyclic U L) (s : Near S u v) (i : ℕ) (m : Set.MapsTo T.pt U S := by exact Set.mapsTo_univ _ _) :
    Disjoint U (Y.supp (T.tor V (i + 1 + 1))) ↔ Disjoint U (Y.supp (T.tor K (i + 1))) :=
  (h.like_shift s.short i).disjoint_iff.trans <| .symm <| Mod.Like.disjoint_iff <| .mono (T.like_tor (.of_isoOn (Mod.toImage u)
    (.mk (.of_comp (g := u.hom.range.subtype) s.inj) (.of_surjective (Mod.toImage_surjective u)))) _) m

theorem near_injOn (h : T.Acyclic U V) (s : Near S u v) (m : Set.MapsTo T.pt U S := by exact Set.mapsTo_univ _ _) : Y.InjOn U (T.map u).hom :=
  (injOn_map_incl s.inj m).1 (h.injOn s.short)

theorem near_cokernel (hK : T.Acyclic U K) (h : T.Acyclic U L) (s : Near S u v) (j : Y.InjOn U (T.map u).hom)
    (m : Set.MapsTo T.pt U S := by exact Set.mapsTo_univ _ _) : T.Acyclic U V
  | 0 => (h.first_iff s m).2 j
  | i + 1 => (h.shift_iff s i m).2 (hK i)

theorem syz (h : T.Acyclic U V) : T.Acyclic U (syz V) := fun i => T.tor_add_two V i ▸ h (i + 1)

end Acyclic
end RightExact

namespace Map
open RightExact
variable {f : Map Y X}

instance flat_pull (f : Map Y X) (M : Type) [AddCommGroup M] [Module X.A M] [Module.Flat X.A M] : Module.Flat Y.A (f.Pull M) :=
  letI := f.ring.toAlgebra; Module.Flat.baseChange X.A Y.A M

theorem _root_.RamanujanBound.Variety.Tor.Near.pull (s : Near .univ u v) (a : f.Acyclic .univ V) : Near .univ (f.pullMap u) (f.pullMap v) :=
  ⟨a.near_injOn s, f.pullLin_exact s.exact s.surj, f.pullLin_surjective s.surj⟩

theorem FlatOn.acyclic (h : f.FlatOn .univ) (V : X.Mod) : f.Acyclic .univ V := acyclic_of_injOn (T := f.rightExact) h V

theorem injOn_pull_comp (f : Map Y X) (e : Map W Y) (u : K ⟶ L) {U : Set W.Point} :
    W.InjOn U ((f.comp e).pullMap u).hom ↔ W.InjOn U (e.pullMap (f.pullMap u)).hom :=
  injOn_congr (a := (f.pullComp K e).hom.hom) (b := (f.pullComp L e).hom.hom) (.of_bijective (Mod.equiv (f.pullComp K e)).bijective)
    (.of_injective (Mod.equiv (f.pullComp L e)).injective) (Pull.ext _ (by simp))

theorem tor_pull_iff (a : f.Acyclic .univ V) (e : Map W Y) (i : ℕ) :
    Disjoint .univ (W.supp (e.tor (f.pull V) (i + 1))) ↔ Disjoint .univ (W.supp ((f.comp e).tor V (i + 1))) := by
  have p (V : X.Mod) : e.Acyclic .univ (f.pull (cover V)) := acyclic_of_flat (f.flat_pull _)
  have q (V : X.Mod) : (f.comp e).Acyclic .univ (cover V) := acyclic_of_flat inferInstance
  induction i generalizing V with
  | zero => exact ((p V).first_iff ((short_cover V).near.pull a)).trans (((q V).first_iff (short_cover V).near).trans (f.injOn_pull_comp e _)).symm
  | succ i ih => exact ((p V).shift_iff ((short_cover V).near.pull a) i).trans ((ih a.syz).trans ((q V).shift_iff (short_cover V).near i).symm)

theorem acyclic_pull_iff (a : f.Acyclic .univ V) (e : Map W Y) : e.Acyclic .univ (f.pull V) ↔ (f.comp e).Acyclic .univ V :=
  forall_congr' (tor_pull_iff a e)

theorem finiteTor_iff : f.FiniteTor ↔ ∃ d, ∀ (V : X.Mod) (i : ℕ), Disjoint .univ (Y.supp (f.tor V (i + d + 1))) := by
  simp only [Mod.disjoint_univ_supp]
  refine ⟨fun ⟨d, h⟩ => ⟨d, fun V i => h V _ (by omega)⟩, fun ⟨d, h⟩ => ⟨d, fun V i l => ?_⟩⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + d + 1 := ⟨i - d - 1, by omega⟩
  exact h V j

theorem FiniteTor.of_flat (h : f.FlatOn .univ) : f.FiniteTor := finiteTor_iff.2 ⟨0, h.acyclic⟩
theorem FiniteTor.of_bijective (h : Bijective f.ring) : f.FiniteTor := .of_flat (flatOn_of_ring (.of_bijective h))

theorem bijective_of_inverse {e : Map X Y} (h : f.comp e = .id X) (h' : e.comp f = .id Y) : Bijective f.ring :=
  bijective_iff_has_inverse.2 ⟨e.ring, fun a => congr(($h).ring a), fun a => congr(($h').ring a)⟩

theorem FiniteTor.of_inverse {e : Map X Y} (h : f.comp e = .id X) (h' : e.comp f = .id Y) : f.FiniteTor := .of_bijective (bijective_of_inverse h h')

theorem FiniteTor.of_smooth [X.Projective] (h : ∀ y, Algebra.IsSmoothAt k (f.pt y).ideal) : f.FiniteTor := by
  refine finiteTor_iff.2 ⟨X.dim, fun V i => disjoint_tor (S := .range f.pt) (n := X.dim) ?_ (fun y _ => ⟨y, rfl⟩) (by omega)⟩
  rintro _ ⟨y, rfl⟩
  have := h y
  have : IsRegularLocalRing (f.pt y).Ring := RegularLocal.of_formallySmooth k
  obtain ⟨x, -, e⟩ := (f.pt y).exists_height_eq
  exact RegularLocal.hasProjectiveDimensionLE ((IsLocalization.AtPrime.ringKrullDim_eq_height (f.pt y).ideal (f.pt y).Ring).trans_le
    (WithBot.coe_le_coe.2 (e.trans_le (Nat.cast_le.2 ((Nat.sub_le ..).trans x.dim_le))))) _

instance (priority := 1100) finiteTor_smooth [h : X.IsSmooth] [X.Projective] (f : Map Y X) : f.FiniteTor := .of_smooth fun _ => h.out _ (by simp)
instance finiteTor_id : (Map.id X).FiniteTor := .of_bijective bijective_id
instance finiteTor_fst : (X.fst Y).FiniteTor := .of_flat (flatOn_of_ring (flat_fst X Y))
instance finiteTor_snd : (X.snd Y).FiniteTor := .of_flat (flatOn_of_ring (flat_snd X Y))

instance finiteTor_comp (f : Map Y X) (e : Map W Y) [h : f.FiniteTor] [h' : e.FiniteTor] : (f.comp e).FiniteTor := by
  obtain ⟨d, h⟩ := finiteTor_iff.1 h
  obtain ⟨d', h'⟩ := finiteTor_iff.1 h'
  refine finiteTor_iff.2 ⟨d' + d, fun V i => ?_⟩
  rw [← add_assoc, Map.tor, tor_iterate]
  exact (tor_pull_iff (fun j => f.rightExact.tor_iterate j d V ▸ h V j) e _).1 (h' _ i)

end Map
end RamanujanBound.Variety
