import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.ThreeSystems
namespace ArtinSoluble.R.Glue
variable {R S P G : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G] {u : R} {f : Fin 5 → R} {F : Frame G}
  {Pr : Probing F.ι} {p : ℕ} [Fact p.Prime] {D : Family P G Pr.Stage u f}
  (h : D.Hyp p) (hS : RingHyp p (algebraMap R S u)) (hM : D.Models S)
include h hS hM

theorem Family.Hyp.raw : (D.tri (.hat u f S)).Raw p := by
  have E t := CubeSys.exact_two (h.shortExact_inc_toCoker (.hat u f S) t) (h.lifted hS hM (some t)).h3
  have X w := (h.lifted hS hM w).raw (h.qis hS w)
  exact ⟨X none, fun t => X (some t),
    fun t => (h.liftedY hS hM t).raw fun k e => quasiIso_res_quotient (E t).1 (E t).2 (h.qis hS _ k e) (h.qis hS _ k e),
    fun t => (E t).1, fun t => (E t).2, fun t => (h.lifted hS hM (some t)).matrix (by simp)⟩

theorem Family.Hyp.isRed (w a) : ((D.change (Coeff.red u f S) w).two.app a).IsRed (algebraMap R S u) :=
  (h.lifted hS hM w).isRed a

theorem Family.Hyp.isRedY (t a) : ((D.changeY (Coeff.red u f S) t).two.app a).IsRed (algebraMap R S u) :=
  (h.liftedY hS hM t).isRed a

end ArtinSoluble.R.Glue
