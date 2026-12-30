import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Cartesian
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.QuasicoherentBaseChange
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.RegularSequence
import Gln.GaussianModel.Cohomology.Motive.ProductMaps
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HigherDirectImages
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong

namespace RamanujanBound.Variety.Map
open Function
open CategoryTheory hiding Mod

variable {k : Type} [Field k] {W X Y W' X' Y' : Variety k} {f : Map Y X} {g : Map X' X} {f' : Map Y' X'} {g' : Map Y' Y}

theorem Cartesian.acyclic_paste (c : Cartesian f g f' g') {e : Map W Y} {N : X'.Mod} (a : f.Acyclic .univ (g.push N))
    (b : (f.comp e).Acyclic .univ (g.push N)) {P : Y'.Mod} (d : Y.G) (i : (f'.pull N).twist (g'.deg d) ≅ P) : e.Acyclic .univ (g'.push P) := by
  have twist (V : Y.Mod) (h : e.Acyclic .univ V) : e.Acyclic .univ (V.twist d) := e.acyclic_of_equiv (V := V.twist d) h (.refl _ _)
  exact (twist _ (((acyclic_pull_iff a e).2 b).of_iso (Mod.isoOfBijective _ (c.flip.exchange_bijective N)))).of_iso (g'.pushTwist _ d ≪≫ g'.pushCongr i)

theorem Cartesian.independent (c : Cartesian f g f' g') {e : Map W Y} (a : f.Independent g) (b : (f.comp e).Independent g) : e.Independent g' := by
  apply independent_of
  intro y
  obtain ⟨s, mem, out⟩ := exists_form (f'.pt y).relevant
  obtain ⟨N, ι, flat, chart, iso⟩ := Mod.exists_onChart mem
  refine ⟨f'.pull N, f'.pullStructureSheafIso.symm.hom ≫ f'.pullMap ι, ((iso.pull f').mono (Set.singleton_subset_iff.2 out)).comp (.of_bijective (Mod.equiv f'.pullStructureSheafIso.symm).bijective),
    fun d => ?_⟩
  obtain ⟨p, q, rfl⟩ := c.deg_surj d
  have key (P Q : Y'.Mod) (i : P ≅ Q.twist (f'.deg q)) : P.twist (g'.deg p) ≅ Q.twist (g'.deg p + f'.deg q) :=
    (Mod.twistFunctor _).mapIso i ≪≫ Q.twistTwist _ _ _ (add_comm ..)
  exact c.acyclic_paste (a.symm (N.twist q) flat chart) (b.symm (N.twist q) flat chart) p (key _ _ (f'.pullTwist N q))

theorem supp_push_sections [X.Projective] [Y.Projective] (f : Map Y X) [f.Linear] (N : Y.Mod) : X.supp (f.push (N.H 0)) ⊆ .range f.pt := by
  have i := (IsoOn.push_H f (U := (Set.range f.pt)ᶜ) (u := (0 : N ⟶ N)) (fun y h => (h ⟨y, rfl⟩).elim) f.isClosedMap.isClosed_range.isOpen_compl 0).inj
  rw [show Mod.mapH (0 : N ⟶ N) 0 = 0 from Mod.hom_injective mapH_zero, show f.pushMap 0 = 0 from f.pushFunctor.map_zero ..] at i
  exact fun x => not_imp_not.1 fun h => Module.notMem_support_iff'.2 fun m => Variety.injOn_iff.1 i x h m rfl

theorem independent_of_flatOn [X.Projective] [X'.Projective] [g.Linear] (h : f.FlatOn (f.pt ⁻¹' .range g.pt)) : f.Independent g :=
  Independent.symm fun N _ ⟨_, mem, b⟩ => (RightExact.acyclic_of_injOn (T := f.rightExact) (U := f.pt ⁻¹' .range g.pt) h _).generise fun y _ m =>
    ⟨y, g.supp_push_sections N ((InjOn.of_injective (S := .univ) (g.pushMap_injective (u := N.toH)
      (toH_bijective_of_chart (Ideal.le_radical mem) b).1)).supp ⟨trivial, m⟩), le_rfl⟩

theorem Cartesian.independent_of_flat [X.Projective] [X'.Projective] [g.Linear] (c : Cartesian f g f' g') (e : Map W Y)
    (h : f.FlatOn (f.pt ⁻¹' .range g.pt)) (h' : (f.comp e).FlatOn ((f.comp e).pt ⁻¹' .range g.pt)) : e.Independent g' :=
  c.independent (independent_of_flatOn h) (independent_of_flatOn h')

theorem Cartesian.between {e : Map W Y} {e' : Map W' Y'} {g'' : Map W' W} {p p'} (c : Cartesian f g f' g') (d : Cartesian p g p' g'')
    (a : f.ring.Flat) (b : p.ring.Flat) (w : e.comp g'' = g'.comp e') (x : f.comp e = p) (y : f'.comp e' = p') : Cartesian e g' e' g'' ∧ e.Independent g' := by
  subst x y
  exact ⟨(c.paste_iff w).1 d, c.independent ((flatOn_of_ring a).independent g).symm ((flatOn_of_ring b).independent g).symm⟩

theorem square_prodMap (f : Map X' X) (g : Map Y' Y) [f.Linear] [g.Linear] :
    Cartesian (f.prodMap (.id Y)) ((Map.id X).prodMap g) (f.prodMap (.id Y')) ((Map.id X').prodMap g) ∧
      (f.prodMap (.id Y)).Independent ((Map.id X).prodMap g) :=
  (cartesian_snd g X).flip.between (cartesian_snd g X').flip (flat_snd ..) (flat_snd ..) (by simp) (by simp) (by simp)

theorem square_graph (f : Map Y X) (e : Map W Y) [f.Linear] [e.Linear] :
    Cartesian ((Map.id X).prodMap e) (f.pair (.id Y)) e ((f.comp e).pair (.id W)) ∧ ((Map.id X).prodMap e).Independent (f.pair (.id Y)) :=
  have d : Cartesian e (.id Y) e (.id W) := (cuts_of_inverse (e := .id Y) rfl rfl).cartesian (by simpa using cuts_of_inverse (f := .id W) (e := .id W) rfl rfl) rfl
  ((cartesian_snd e X).flip.between d.flip (flat_snd ..) (.id _) (by simp) (by simp) (by simp)).imp .flip .symm

instance finiteTor_prodMap (f : Map X' X) (g : Map Y' Y) [f.Linear] [g.Linear] [f.FiniteTor] [g.FiniteTor] : (f.prodMap g).FiniteTor := by
  have := (cartesian_fst f Y).flip.finiteTor ((flatOn_of_ring (flat_fst X Y)).independent f).symm
  have := (cartesian_snd g X').flip.finiteTor ((flatOn_of_ring (flat_snd X' Y)).independent g).symm
  simpa using finiteTor_comp (f.prodMap (.id Y)) ((Map.id X').prodMap g)

instance finiteTor_pair [h : X.IsSmooth] [X.Projective] (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] [g.FiniteTor] : (f.pair g).FiniteTor := by
  have : (X.prod X).IsSmooth := ⟨by simpa only [Ideal.map_bot, sup_idem] using h.out.prod h.out⟩
  have := (square_graph (.id X) f).1.finiteTor (square_graph (.id X) f).2
  simpa using finiteTor_comp ((Map.id X).prodMap g) (((Map.id X).comp f).pair (.id W))

instance finiteTor_pair' [Y.IsSmooth] [Y.Projective] (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] [f.FiniteTor] : (f.pair g).FiniteTor := by
  have : ((Y.snd X).pair (Y.fst X)).FiniteTor := .of_inverse (e := (X.snd Y).pair (X.fst Y)) (by simp) (by simp)
  simpa using finiteTor_comp ((Y.snd X).pair (Y.fst X)) (g.pair f)

end RamanujanBound.Variety.Map
