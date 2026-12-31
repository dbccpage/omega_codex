import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TriplePole.WeierstrassAtTangent
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPreparation.MassesAsIntegrals
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.IwasawaDerivations
noncomputable section
open scoped Classical
namespace ArtinAllFields.EisensteinLadder.TriplePole
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev DualNumber
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R R' : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
  {n : ℕ} {S T : F.Lev} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ Ξ : S.BoundedMeasures 𝔰} {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {x : Pt O (S.Tor (n + 1)) R} {c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]}

theorem snd_eq (hθ : Reduces θ) (le : S.DeepLE T) (hΞ : Reduces Ξ) (hc : T.IsAxis c) [IsLocalRing R] [IsNoetherianRing R] [IsNoetherianRing R'] (hx : IsNilpotentEisensteinPoint 𝔰 x)
    (c' : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) (h : ∀ U : OpenSubgroup T.LevelClassGroup, CommGroup.torsion _ ≤ U.toSubgroup → ∀ [PComplete p (MonoidAlgebra R (T.LevelClassGroup ⧸ U.toSubgroup))],
      (psum j (θ.weier c (jet (x.fin U) (c'.comp (.snd _ _))))).snd = (psum j (Ξ.weier c (jet (x.fin U) (c'.comp (.snd _ _))))).snd)
    {g : R →+* R'} {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R'} (hy : y.fst = x.map g) (ht : tors O _ ≤ RingHom.ker y.snd) [i : PComplete p R'] :
    (psum j (θ.weier c (jet y (c'.comp (.snd _ _))))).snd = (psum j (Ξ.weier c (jet y (c'.comp (.snd _ _))))).snd := by
  obtain ⟨v, hv⟩ : ∃ v : ∀ (R : Type) [CommRing R], Pt O (S.Tor (n + 1) × T.LevelClassGroup) R → R, ∀ {R} [CommRing R] (_ : PComplete p R) y,
      v R y = (psum j (θ.weier c (jet y (c'.comp (.snd _ _))))).snd - (psum j (Ξ.weier c (jet y (c'.comp (.snd _ _))))).snd :=
    ⟨fun R _ y => if _ : PComplete p R then (psum j (θ.weier c (jet y (c'.comp (.snd _ _))))).snd - (psum j (Ξ.weier c (jet y (c'.comp (.snd _ _))))).snd else 0,
      fun i _ => dif_pos i⟩
  have nat {A B : Type} [CommRing A] [CommRing B] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) A) (g : A →+* B) (o : AdicCompletionLimits.IsNilpotentOnAndInverts (S.eis O _) x.centre.primeCompl y.fst) :
      g (v A y) = v B (y.map g) := by
    have k : IsNilpotentEisensteinPoint 𝔰 y.fst := ⟨o.nil.imp fun _ e => by rwa [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker], fun a m => o.isUnit a fun u => u (hx.unit a m)⟩
    have a := pc k.prime (.id A)
    have b := pc k.prime g
    rw [hv a, hv b, jet_map, psum_weier hθ le hc (k.jet _), psum_weier hΞ le hc (k.jet _)]
    simp only [dualNumberMap_apply, map_sub]
  obtain ⟨f, nf, e⟩ := AdicCompletionLimits.IsValues.exists_isNat (p := p) (I := S.eis O _) (M := x.centre.primeCompl) (V := fun R _ y r => r = v R y)
    ⟨fun _ _ _ _ _ => ⟨_, rfl⟩, fun _ _ _ _ _ _ y g o r e => (congrArg g e).trans (nat y g o), fun _ _ _ _ _ _ y g o _ r e => ⟨_, rfl, (nat y g o).trans e.symm⟩⟩
  have ov {A : Type} [CommRing A] (g : R →+* A) : AdicCompletionLimits.IsNilpotentOnAndInverts (S.eis O _) x.centre.primeCompl (x.map g) :=
    ⟨(hx.map g).nil.imp fun _ e => by rwa [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow], fun a m => IsUnit.map g (not_not.1 m)⟩
  have oy := ov g
  rw [← hy] at oy
  rw [← sub_eq_zero, ← hv i, ← e _ y oy]
  have z (U : OpenSubgroup T.LevelClassGroup) (t : CommGroup.torsion _ ≤ U.toSubgroup) : f _ (x.fin U) = 0 := by
    have i := pc hx.prime (algebraMap R (MonoidAlgebra R (T.LevelClassGroup ⧸ U.toSubgroup)))
    have := IsNoetherianRing.of_finite R (MonoidAlgebra R (T.LevelClassGroup ⧸ U.toSubgroup))
    rw [e _ _ (by rw [Pt.fin, Pt.fst, Pt.map_pull, ← Pt.fst, Pt.germ_fst, Pt.map_map]; exact ov _), hv i, h U t, sub_self]
  have := oy.isCompleteAndInverts₂
  have := this.complete
  apply WeierstrassPreparation₂.eq_zero_of_fin hx.over.complete nf z hy <;> with_reducible assumption

theorem dvd_val (hθ : Reduces θ) (le : S.DeepLE T) (hx : S.Over 𝔰 x) (hγ : Axis T γ) (hΞ : Reduces Ξ) [IsLocalRing R] [IsNoetherianRing R]
    [IsArtinianRing R] (p2 : p ≠ 2) {d} (hd : ∀ a ∈ maximalIdeal R, a * d = 0) (h : AgreeMod T θ Ξ x d)
    {γ' : F.G → ℤ_[p]} (hγ' : γ' ∈ T.homs ℤ_[p])
    (quiet : ∀ j, ¬ p ∣ j → ∀ f, IsTestFn T f → (∀ g : F.G, BaseChange₃.bar γ' g = 0 → f g = 0) → mass T γ j f θ x = mass T γ j f Ξ x)
    [IsLocalRing R'] [IsArtinianRing R'] (g : R →+* R') (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R') (hy : y.fst = x.map g)
    (ht : tors O _ ≤ RingHom.ker y.snd) (i : Fin (n + 1)) (others : ∀ k ≠ i, IsUnit ((y.pull (mulTw le.le k)).zp T.zeta))
    (h1 : IsUnit ((y.pull (mulTw le.le i)).zp (T.zetaMul fun g => γ g)))
    (h2 : IsUnit ((y.pull (mulTw le.le i)).zp (T.zetaMul γ'))) : Ξ.val T y ∣ θ.val T y := by
  replace hx := nl hx
  have ny : IsNilpotentEisensteinPoint 𝔰 y.fst := by rw [hy]; exact hx.map g
  by_cases ud : IsUnit d
  · have z (a) (m : a ∈ S.eis O (n + 1)) : y.fst a = 0 := by rw [hy, Pt.map_apply, ud.mul_left_eq_zero.1 (hd _ (hx.elt m).not_isUnit), map_zero]
    exact (reduce hΞ le ny (.id _) z others).dvd.trans (reduce hθ le ny (.id _) z others).dvd'
  obtain ⟨c, ax⟩ := hγ
  obtain ⟨c', e⟩ : ∃ c' : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], ∀ g, (c' (T.toCl g)).toAdd = γ' g := BaseChange₃.ConicCount.exists_desc hγ'
  have hc := ax.axis
  have := pc hx.prime g
  have : Module.Finite R' R'[ε] := inferInstanceAs (Module.Finite R' (R' × R'))
  have := IsNoetherianRing.of_finite R' R'[ε]
  have pd := hd _ hx.prime.not_isUnit
  have tj : tors O _ ≤ RingHom.ker (jet y (c'.comp (.snd _ _))).snd := by
    rw [tors, Pt.augIdeal_le_ker] at ht ⊢
    intro a t
    have : c' a = 1 := (c'.toMonoidHom.isOfFinOrder t).eq_one'
    rw [Pt.snd, jet_pull]
    exact Units.ext (TrivSqZeroExt.ext ((jet_fst ..).trans (congrArg Units.val (ht a t))) ((jet_of ..).trans (by simp [this])))
  have dv := WeierstrassPreparation₂.agree_coeff hθ le hΞ hc h (g := (algebraMap R' R'[ε]).comp g) (y := jet y (c'.comp (.snd _ _))) (by rw [fst_jet, hy, Pt.map_map]) (ny.jet c').over tj
  generalize (algebraMap R' R'[ε]).comp g = g' at dv
  simp only [Polynomial.coeff_sub] at dv
  have key := pole (p := p) (monic hθ le hc (ny.jet c')) (monic hΞ le hc (ny.jet c')) (d := g' d) (by simpa using congrArg g' (hd d ud)) (by simpa using congrArg g' pd) dv
    fun j nd => snd_eq hθ le hΞ hc hx c' (fun U t _ => snd_psum_weier_jet_eq hθ le ax hΞ hx pd h e (quiet j nd) t) hy ht
  have lo {θ : S.BoundedMeasures 𝔰} (hθ : Reduces θ) : (θ.weier c (jet y (c'.comp (.snd _ _)))).map low = θ.weier c y := by
    have : (jet y (c'.comp (.snd _ _))).map low = y := RingHom.ext (jet_fst _ _)
    rw [← weier_map hθ le hc (ny.jet c').over _ (by rw [this]; exact ny.over), this]
  have ev (W : Polynomial R'[ε]) : (W.eval 1).fst = (W.map low).eval 1 := by simp
  simp only [ev, ← Polynomial.derivative_map, lo hθ, lo hΞ] at key
  refine (at_one hΞ le hc ny).dvd.trans (Dvd.dvd.trans ?_ (at_one hθ le hc ny).dvd')
  by_cases u : IsUnit ((Ξ.weier c y).eval 1)
  · exact u.dvd
  have u₁ := unit_snd hΞ le ny others ax.eq h1 (at_jet hΞ le hc ny) (by simpa using u)
  have u₂ := unit_snd hΞ le ny others e h2 (at_one hΞ le hc (ny.jet c')).dvd' (by rwa [ev, lo hΞ])
  have two : IsUnit (2 : R') := isUnit_of_dvd_unit ((Fact.out : p.Prime).odd_of_ne_two p2).natCast.add_one.two_dvd ny.prime.isUnit_add_one
  exact ((two.mul u₂).mul (by simpa using u₁)).dvd_mul_left.1 key

end ArtinAllFields.EisensteinLadder.TriplePole
