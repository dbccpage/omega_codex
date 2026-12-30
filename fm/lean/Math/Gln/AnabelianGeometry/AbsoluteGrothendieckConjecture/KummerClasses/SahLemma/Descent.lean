import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.SahLemma.Roots
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.SahLemma
open AbsoluteGrothendieck.DegreeOnePrimeRigidity NumberField
noncomputable section

theorem sa_desc : DescentStep₂ := by
  intro k K _ _ _ _ σ x y' hy
  let _ : Algebra k K := σ.toAlgebra
  have hpos : 0 < Module.finrank k K := Module.finrank_pos
  let Nm : Kˣ →* kˣ := Units.map (Algebra.norm k : K →* k)
  refine (sa_root k x (Module.finrank k K) (Nm y') hpos fun M => ?_).imp fun y hy => hy.2
  obtain ⟨z, hz⟩ := hy M
  refine ⟨Nm z, ?_⟩
  apply Units.val_injective
  have h1 := congrArg (fun u : Kˣ => Algebra.norm k (u : K)) hz
  simp only [Hat.map, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow] at h1
  rw [show σ ((x.1 M : kˣ) : k) = algebraMap k K ((x.1 M : kˣ) : k) from rfl,
    Algebra.norm_algebraMap] at h1
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Nm, Units.coe_map, h1]

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.SahLemma
