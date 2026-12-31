import Gln.GaussianModel.Cohomology.Variety.Components
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.Codimension
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps

noncomputable section
namespace RamanujanBound.Variety
open Function

variable {k : Type} [Field k] {X Y : Variety k}

theorem Form.IsAffine.formallySmooth_iff [X.Projective] {s : X.Form} (h : s.IsAffine) :
    Algebra.FormallySmooth k s.Chart ↔ ∀ x : X.Point, s.val ∉ x.ideal → Algebra.IsSmoothAt k x.ideal := by
  rw [← Algebra.smoothLocus_eq_univ_iff, Set.eq_univ_iff_forall, h.primes.surjective.forall, Subtype.forall]
  refine forall₂_congr fun x hx => ?_
  let := (x.germ hx).toAlgebra
  have := IsScalarTower.of_algHom (x.germ hx)
  have := h.isLocalization hx
  exact (Algebra.FormallySmooth.iff_of_equiv ((Localization.algEquiv (prime hx).asIdeal.primeCompl x.Local).restrictScalars k)).trans x.smooth_local_iff

theorem PureDim.height_eq [X.Projective] {d : ℕ} (p : X.PureDim d) (x : X.Point) : x.ideal.height = (d - x.dim : ℕ) := by
  obtain ⟨y, -, e⟩ := x.exists_height_eq
  obtain ⟨z, l, q⟩ := p.exists_le x
  exact (e.trans_le (Nat.cast_le.2 (Nat.sub_le_sub_right (p.dim_le y) _))).antisymm (q ▸ Point.le_height l)

namespace Map

variable (f : Map Y X) {g : X.G} {a : X.A} {b : Y.A}

abbrev imageIdeal : Ideal X.A := X.core (RingHom.ker f.ring)

theorem mem_imageIdeal (h : a ∈ X.deg g) : a ∈ f.imageIdeal ↔ f.ring a = 0 := mem_core h

theorem imageIdeal_eq_zero (h : a ∈ f.imageIdeal) : f.ring a = 0 := core_le (I := RingHom.ker f.ring) h

def toPushO : X.O ⟶ f.push Y.O := f.pushLift Y.O X.O f.ring.toSemilinearMap fun _ _ => f.map_mem

theorem fromPush_toPushO (a : X.A) : f.fromPush Y.O (f.toPushO.hom a) = f.ring a := f.fromPush_pushLift ..

class IsClosedImmersion : Prop where
  affine : f.Affine
  surjOn : X.SurjOn .univ f.toPushO.hom

variable [X.Projective] [Y.Projective] [f.Linear]

omit [X.Projective] [Y.Projective] [f.Linear] in
theorem IsClosedImmersion.of_forms [f.Affine] (h : ∀ (x : X.Point) (g), ∀ b ∈ Y.deg (f.deg g),
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ a ∈ X.deg (s.deg + g), f.ring a = f.ring s.val * b) : f.IsClosedImmersion := by
  refine ⟨‹_›, surjOn_iff.2 fun x _ => (f.push Y.O).induction (fun g v m => ?_) ?_⟩
  · obtain ⟨s, n, a, ha, e⟩ := h x g _ (f.fromPush_mem m)
    exact ⟨_, n, a, f.push_eq (f.toPushO.map_mem ha) ((f.push Y.O).smul_mem s.mem m) (by rw [fromPush_toPushO, e, map_smulₛₗ]; rfl)⟩
  · rintro _ _ ⟨a, m, u, e⟩ ⟨b, n, v, q⟩
    exact ⟨_, x.isPrime.mul_notMem m n, b • u + a • v, by rw [map_add, map_smul, map_smul, e, q]; module⟩

instance immersion_graph : ((Map.id Y).pair f).IsClosedImmersion := by
  have : ((Map.id Y).pair f).Affine := ⟨(Ideal.map_mono (Ideal.mul_le_inf.trans inf_le_left)).trans <|
    ((Ideal.map_map (Y.fst X).ring _).trans congr(Y.irr.map ($((Map.id Y).fst_pair f)).ring)).trans_le Affine.out⟩
  refine .of_forms _ fun z g b hb => ?_
  obtain ⟨h, hh⟩ := X.exists_ample
  obtain ⟨n, ⟨c, hc, p⟩, e, he, q⟩ := ((hh (f.pt ((Y.fst X).pt z)) g.2).and (hh ((Y.snd X).pt z) 0)).exists
  have l (a) : ((Map.id Y).pair f).ring ((Y.fst X).ring a) = a := congr(($((Map.id Y).fst_pair f)).ring a)
  have r (a) : ((Map.id Y).pair f).ring ((Y.snd X).ring a) = f.ring a := congr(($((Map.id Y).snd_pair f)).ring a)
  refine ⟨(Y.fst X).form (f.form ⟨_, c, hc⟩) * (Y.snd X).form ⟨_, e, he⟩,
    z.isPrime.mul_notMem (((f.mem_pt hc).trans ((Y.fst X).mem_pt (f.map_mem hc))).not.1 p) (((Y.snd X).mem_pt he).not.1 q), _,
    (Y.prod X).mul_mem ((Y.fst X).map_mem (Y.mul_mem hb (f.map_mem he) rfl)) ((Y.snd X).map_mem hc) (Prod.ext ?_ ?_), ?_⟩
  · exact show g.1 + f.deg g.2 + f.deg (0 + n • h) + 0 = f.deg (g.2 + n • h) + 0 + g.1 by simp; abel
  · exact show 0 + (g.2 + n • h) = 0 + (0 + n • h) + g.2 by abel
  · simp only [Form.val_mul, form_val, map_mul, l, r]; ring

variable [I : f.IsClosedImmersion]

omit [Y.Projective] [f.Linear] in
theorem exists_pow_mul (s : X.Form) (hs : s.val ∈ X.irr) (hb : b ∈ Y.deg (f.deg g)) :
    ∃ n : ℕ, ∃ a ∈ X.deg (n • s.deg + g), f.ring a = f.ring s.val ^ n * b := by
  obtain ⟨n, e⟩ := (Mod.null_iff (Mod.coker f.toPushO)).2 (Set.univ_disjoint.1 (surjOn_iff_disjoint.1 I.surjOn))
    (Submodule.Quotient.mk (f.toPush Y.O g ⟨b, hb⟩)) _ hs
  obtain ⟨a, ha, q⟩ := Mod.exists_preimage f.toPushO ((f.push Y.O).smul_mem (X.pow_mem s.mem n) (f.toPush_mem Y.O ⟨b, hb⟩)) ((Submodule.Quotient.mk_eq_zero _).1 e)
  exact ⟨n, a, ha, by rw [← fromPush_toPushO, q, map_smulₛₗ, fromPush_toPush, map_pow]; rfl⟩

theorem range_pt_eq : Set.range f.pt = X.zeros f.imageIdeal := Set.ext fun x => by
  refine ⟨fun ⟨y, e⟩ => e ▸ f.le_pt.2 (Ideal.map_le_iff_le_comap.2 fun a m => by simp [f.imageIdeal_eq_zero m]), fun l => f.mem_range_pt.2 fun s H => ?_⟩
  obtain ⟨t, m, n⟩ := x.exists_form
  have := I.affine
  obtain ⟨r, e⟩ : IsNilpotent (f.ring t.val * f.ring s.val) := nilpotent_iff_mem_prime.2 fun P p => by
    by_cases c : Y.irr ≤ P
    exacts [P.mul_mem_right _ (p.radical_le_iff.2 c (Affine.mem_radical f (Ideal.le_radical m))), P.mul_mem_left _ (core_le (H (.of P c)))]
  exact (x.isPrime.mem_or_mem (x.isPrime.mem_of_pow_mem r (l ((f.mem_imageIdeal ((t * s) ^ r).mem).2 (by simpa using e))))).resolve_left n

instance isSmooth_image [Y.IsSmooth] : (X.cut f.imageIdeal).IsSmooth := (isSmooth_iff _).2 fun z => by
  have := I.affine
  let i := X.cutMap f.imageIdeal
  let j := f.toCut f.imageIdeal fun _ => f.imageIdeal_eq_zero
  obtain ⟨s, m, n⟩ := (i.pt z).exists_form
  refine (Form.isAffine (s := i.form s) (Affine.mem_radical i (Ideal.le_radical m))).formallySmooth_iff.1 ?_ z ((i.mem_pt s.mem).not.1 n)
  have := (Form.isAffine (s := j.form (i.form s)) (Affine.mem_radical f (Ideal.le_radical m))).formallySmooth_iff.2 fun y _ => Y.isSmooth_iff.1 ‹_› y
  have bij : Bijective (j.onChart (i.form s)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v e => ?_, fun v => ?_⟩
    · obtain ⟨n, a, ha, rfl⟩ := Form.exists_frac _ v
      rw [j.onChart_frac _ ha, Form.frac_eq_zero _ (by simpa using j.map_mem ha)] at e
      refine (Form.frac_eq_zero _ ha).2 (e.imp fun r e => ?_)
      obtain ⟨a, ha, rfl⟩ := ha
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((f.mem_imageIdeal (X.mul_mem (X.pow_mem s.mem r) ha rfl)).2 (by rw [map_mul, map_pow]; exact e))
    · obtain ⟨n, b, hb, rfl⟩ := Form.exists_frac _ v
      obtain ⟨r, a, ha, e⟩ := f.exists_pow_mul s m (g := n • s.deg) (b := b) (by rw [map_nsmul]; exact hb)
      rw [← add_smul] at ha
      exact ⟨_, (j.onChart_frac (i.form s) (n := r + n) (i.map_mem ha)).trans ((congrArg _ e).trans ((j.form (i.form s)).frac_cancel r n b))⟩
  exact .of_equiv (AlgEquiv.ofBijective (j.chartAlg (i.form s) (t := j.form (i.form s)) ⟨1, by simp⟩) bij).symm

theorem isLocalCompleteIntersectionOf_imageIdeal [X.IsSmooth] [Y.IsSmooth] {d c : ℕ} (p : X.PureDim (d + c)) (q : Y.PureDim d) : X.IsLocalCompleteIntersectionOf f.imageIdeal c := fun x hx => by
  have := I.affine
  refine (SmoothAlong.isLocalCompleteIntersection_of_smoothAlong (fun x _ => X.isSmooth_iff.1 ‹_› x) IsSmooth.out x hx).imp fun l e => ⟨e, ?_⟩
  obtain ⟨z, rfl⟩ := f.range_pt_eq.ge hx
  obtain ⟨y, le, m⟩ := z.exists_isMin_le
  obtain ⟨s, hs, H⟩ := e.spread
  replace e := H (f.pt y) (hs <| f.pt_mono le ·)
  have span {a} := IsLocalization.algebraMap_mem_map_algebraMap_iff (f.pt y).ideal.primeCompl (f.pt y).Ring (Ideal.ofList (l.map Form.val)) a
  have E : (f.pt y).Equations (f.pt y).ideal l := by
    refine ⟨fun s m => f.range_pt_eq.le ⟨y, rfl⟩ (e.mem s m), e.regular, fun a ha => span.1 (le_of_forms (J := ((Ideal.ofList (l.map Form.val)).map (algebraMap _ (f.pt y).Ring)).comap (algebraMap X.A _))
      (fun a ha => span.2 ?_) ha)⟩
    obtain ⟨b, n, z⟩ := (y.algebraMap_ring_eq_zero (f.map_mem a.mem)).1 <| (IsLocalization.map_eq_zero_iff y.ideal.primeCompl ..).2 <| by
      simpa using (Point.mem_isMin_iff m le_rfl).1 ((f.mem_pt a.mem).1 ha)
    obtain ⟨g, -, c, hc, nc⟩ := Map.Finite.out (f := f) y (-b.deg)
    obtain ⟨t, i, nt⟩ := (f.pt y).exists_form
    obtain ⟨r, u, hu, eq⟩ := f.exists_pow_mul t i (g := g) (Y.mul_mem hc b.mem)
    obtain ⟨v, nv, h⟩ := e.span (u * a.val) ((f.mem_imageIdeal (X.mul_mem hu a.mem rfl)).2 (by simp [eq, mul_assoc, z]))
    refine ⟨v * u, (f.pt y).isPrime.mul_notMem nv ?_, by rwa [mul_assoc]⟩
    rw [f.mem_pt hu, eq]
    exact y.isPrime.mul_notMem (Form.pow_notMem_point (s := f.form t) ((f.mem_pt t.mem).not.1 nt) r) (y.isPrime.mul_notMem nc n)
  rw [Nat.cast_injective ((E.length_eq_height le_rfl).trans (p.height_eq _)), f.dim_pt, q y m, Nat.add_sub_cancel_left]

end Map
end RamanujanBound.Variety
