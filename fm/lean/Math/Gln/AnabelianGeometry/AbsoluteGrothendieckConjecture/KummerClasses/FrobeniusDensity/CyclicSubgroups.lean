import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.RamificationStatements
set_option autoImplicit false
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃

theorem fr_grp_div_dvd {n d : ℕ} (hd : d ∣ n) : n / d ∣ n := Nat.div_dvd_of_dvd hd

theorem fr_grp : CyclicSubgroupOfIndex := by
  intro G _ _ hG d hd
  letI : CommGroup G := IsCyclic.commGroup
  refine ⟨(powMonoidHom (Nat.card G / d) : G →* G).ker, ?_, ?_⟩
  · rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right (fr_grp_div_dvd hd)]
  · intro D
    constructor
    · intro hle
      have h := Subgroup.card_dvd_of_le hle
      rwa [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right (fr_grp_div_dvd hd)] at h
    · intro hdv x hx
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      obtain ⟨c, hc⟩ := hdv
      have h1 : (⟨x, hx⟩ : D) ^ Nat.card D = 1 := pow_card_eq_one'
      have h2 : x ^ Nat.card D = 1 := by
        have := congrArg Subtype.val h1
        rwa [Subgroup.coe_pow, Subgroup.coe_one] at this
      rw [hc, pow_mul, h2, one_pow]

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
