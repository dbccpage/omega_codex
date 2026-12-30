import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TriplePole.TangentVector
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TriplePole.DualNumbers
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPolynomials
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
open scoped Classical
namespace ArtinAllFields.EisensteinLadder.TriplePole
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev DualNumber
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R R' : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
  {n : ℕ} {S T : F.Lev} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ Ξ : S.BoundedMeasures 𝔰} {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {x : Pt O (S.Tor (n + 1)) R} {c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]}
  {y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R}

variable (𝔰 x) in
structure IsNilpotentEisensteinPoint : Prop where
  nil : IsNilpotent ((S.eis O _).map x)
  unit : ∀ a ∉ 𝔰, IsUnit (x a)

theorem IsNilpotentEisensteinPoint.over (h : IsNilpotentEisensteinPoint 𝔰 x) : S.Over 𝔰 x := ⟨complete_of_nilpotent h.nil, h.unit⟩

theorem IsNilpotentEisensteinPoint.map (h : IsNilpotentEisensteinPoint 𝔰 x) (g : R →+* R') : IsNilpotentEisensteinPoint 𝔰 (x.map g) :=
  ⟨by rw [Pt.map, ← Ideal.map_map]; exact h.nil.map (Ideal.mapHom g), fun a m => (h.unit a m).map g⟩

theorem IsNilpotentEisensteinPoint.elt (h : IsNilpotentEisensteinPoint 𝔰 x) {a} (m : a ∈ S.eis O _) : IsNilpotent (x a) := h.nil.imp fun k e => e.le (Ideal.pow_mem_pow (Ideal.mem_map_of_mem x m) k)

theorem IsNilpotentEisensteinPoint.prime (h : IsNilpotentEisensteinPoint 𝔰 x) : IsNilpotent (p : R) := map_natCast x p ▸ h.elt (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

theorem nl [IsArtinianRing R] (h : S.Over 𝔰 x) : IsNilpotentEisensteinPoint 𝔰 x :=
  have := h.complete
  ⟨(IsArtinianRing.isNilpotent_jacobson_bot (R := R)).imp fun k e => le_bot_iff.1 ((Ideal.pow_right_mono (IsAdicComplete.le_jacobson_bot _) k).trans e.le), h.isUnit⟩

theorem fst_jet [PComplete p R] : (jet y (c.comp (.snd _ _))).fst = y.fst.map (algebraMap R _) := (jet_pull ..).trans (jet_one _ _ fun _ => map_one c)

theorem IsNilpotentEisensteinPoint.jet [PComplete p R] (h : IsNilpotentEisensteinPoint 𝔰 y.fst) (c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) : IsNilpotentEisensteinPoint 𝔰 (jet y (c.comp (.snd _ _))).fst := by rw [fst_jet]; exact h.map _

theorem IsNilpotentEisensteinPoint.fin (h : IsNilpotentEisensteinPoint 𝔰 x) (U : OpenSubgroup T.LevelClassGroup) : IsNilpotentEisensteinPoint 𝔰 (x.fin U).fst := by
  rw [Pt.fin, Pt.fst, Pt.map_pull, ← Pt.fst, Pt.germ_fst]; exact (h.map _).map _

theorem psum_map {W : Polynomial R} (m : W.Monic) (g : R →+* R') (j) : psum j (W.map g) = g (psum j W) := by
  nontriviality R'
  simp only [psum, Polynomial.reverse, m.natDegree_map, Polynomial.reflect_map]
  induction j using Nat.strong_induction_on with | _ j ih =>
  obtain _ | k := j
  · simp [newton]
  rw [newton, newton]
  simp [fun i : Fin k => ih (i + 1) (by omega)]

variable (hθ : Reduces θ) (le : S.DeepLE T)
include hθ le

theorem reduce (h : IsNilpotentEisensteinPoint 𝔰 y.fst) (φ : R →+* R') (z : ∀ a ∈ S.eis O _, φ (y.fst a) = 0) {i} (u : ∀ k ≠ i, IsUnit ((y.pull (mulTw le.le k)).zp T.zeta)) :
    Associated (φ (θ.val T y)) (φ ((y.pull (mulTw le.le i)).zp T.zeta)) := by
  obtain ⟨c, e⟩ := hθ T le
  rw [(RingHom.sub_mem_ker_iff φ).1 (Ideal.map_le_of_le_comap (f := y.fst) (K := RingHom.ker φ) z (e y h.over)), Fintype.prod_eq_prod_compl_mul i, ← mul_assoc]
  exact (associated_unit_mul_left _ _ ((c.isUnit.map y).mul (IsUnit.prod_iff.2 fun k m => u k (by simpa using m)))).map φ

theorem unit_snd [IsLocalRing R] [PComplete p R] (h : IsNilpotentEisensteinPoint 𝔰 y.fst) {i} (u : ∀ k ≠ i, IsUnit ((y.pull (mulTw le.le k)).zp T.zeta)) {f : F.G → ℤ_[p]}
    (e : ∀ g, (c (T.toCl g)).toAdd = f g) (h1 : IsUnit ((y.pull (mulTw le.le i)).zp (T.zetaMul f))) {a} (d : a ∣ θ.val T (jet y (c.comp (.snd _ _))))
    (z : ¬ IsUnit a.fst) : IsUnit a.snd := by
  have r := reduce hθ le (h.jet c) (dmap (residue R)) (fun a m => by
    rw [fst_jet, Pt.map_apply, TrivSqZeroExt.algebraMap_eq_inl]; ext <;> simp [((h.elt m).map (residue R)).eq_zero]) (i := i) fun k ne => by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, jet_pull, Pt.zp, RingHom.comp_apply, jet_fst]; exact u k ne
  by_contra z'
  rw [← residue_ne_zero_iff_isUnit] at z z' h1
  replace d := (map_dvd (dmap (residue R)) d).trans r.dvd
  rw [show dmap (residue R) a = 0 by ext <;> simp [not_not.1 z, not_not.1 z'], zero_dvd_iff] at d
  refine h1 (.trans ?_ (congrArg TrivSqZeroExt.snd d))
  obtain rfl : (fun a => (c a).toAdd) ∘ T.toCl = f := funext e
  rw [(dualNumberMap_apply _ _).2, apply_zetaMul (by exact ⟨⟨_, cont c⟩, rfl⟩), int_comp, jet_pull, Pt.zp, Pt.zp, RingHom.comp_apply, jet_snd, Pt.taylor_mapCoeff]
  rfl

variable (hc : T.IsAxis c)
include hc

theorem monic (h : IsNilpotentEisensteinPoint 𝔰 y.fst) : (θ.weier c y).Monic := ((isWeier_iff hθ le hc h.over).2 rfl).monic

theorem psum_weier (h : IsNilpotentEisensteinPoint 𝔰 y.fst) (g : R →+* R') : psum j (θ.weier c (y.map g)) = g (psum j (θ.weier c y)) := by
  rw [weier_map hθ le hc h.over g (h.map g).over, psum_map (monic hθ le hc h)]

theorem at_one (h : IsNilpotentEisensteinPoint 𝔰 y.fst) : Associated (θ.val T y) ((θ.weier c y).eval 1) := by
  have a : (y.pull (.fst _ (Multiplicative ℤ_[p]))).fst = y := (Pt.pull_pull ..).trans y.pull_id
  have b : (y.pull (.fst _ _)).along c = y := (Pt.pull_pull ..).trans y.pull_id
  have := weier_associated hθ le hc (z := y.pull (.fst _ _))
  rw [a, b] at this
  simpa using this h.over

theorem at_jet [PComplete p R] (h : IsNilpotentEisensteinPoint 𝔰 y.fst) :
    (.inl ((θ.weier c y).eval 1) + .inr ((θ.weier c y).derivative.eval 1) : R[ε]) ∣ θ.val T (jet y (c.comp (.snd _ _))) := by
  obtain ⟨z, a, b, e⟩ : ∃ z : Pt O (_ × Multiplicative ℤ_[p]) R[ε], z.fst = y.map (algebraMap R _) ∧ z.along c = jet y (c.comp (.snd _ _)) ∧
      (z.snd.chr (.ofAdd 1)).1 = 1 + ε := by
    refine ⟨jet (y.pull (.fst _ (Multiplicative ℤ_[p]))) (.snd _ _), ?_, ?_, ?_⟩
    · rw [Pt.fst, jet_pull, jet_one _ _ fun _ => rfl, Pt.pull_pull]; exact congrArg (Pt.map · _) y.pull_id
    · rw [Pt.along, jet_pull, Pt.pull_pull]; exact congrArg (jet · (c.comp (.snd _ _))) y.pull_id
    · rw [Pt.chr_pull, Pt.coe_chr]; ext <;> simp only [jet_of, jet_fst] <;> simp [← Pt.coe_chr]
  have := weier_associated hθ le hc (z := z)
  rw [a, b, e, weier_map hθ le hc h.over _ (h.map _).over, Polynomial.eval_add_of_sq_eq_zero _ _ _ (by simp [sq])] at this
  exact (dvd_of_eq (by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, -Polynomial.eval_map_algebraMap])).trans (this (h.map (algebraMap R R[ε])).over).dvd'

omit hc in
theorem snd_psum_weier_jet_eq [IsLocalRing R] [IsNoetherianRing R] (ax : AxisBy T γ c) (hΞ : Reduces Ξ) (h : IsNilpotentEisensteinPoint 𝔰 x) {d : R} (pd : p * d = 0) (ag : AgreeMod T θ Ξ x d)
    {c' : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]} {γ' : F.G → ℤ_[p]} (e : ∀ g, (c' (T.toCl g)).toAdd = γ' g)
    (quiet : ∀ f, IsTestFn T f → (∀ g : F.G, BaseChange₃.bar γ' g = 0 → f g = 0) → mass T γ j f θ x = mass T γ j f Ξ x)
    {U : OpenSubgroup T.LevelClassGroup} (hU : CommGroup.torsion _ ≤ U.toSubgroup) [PComplete p (MonoidAlgebra R (T.LevelClassGroup ⧸ U.toSubgroup))] :
    (psum j (θ.weier c (jet (x.fin U) (c'.comp (.snd _ _))))).snd = (psum j (Ξ.weier c (jet (x.fin U) (c'.comp (.snd _ _))))).snd := by
  have := pc h.prime (.id R)
  obtain ⟨m, z⟩ := h.prime
  obtain ⟨V, hV, ν, inv, ap⟩ := exists_approx c' (m + 1)
  obtain ⟨φ, eq, co⟩ := jet_fin x h.prime c' (U := U) (V := U ⊓ V) inf_le_left (ν := ν) (fun a b k => inv a b k.2) fun a => by
    simpa [pow_succ, z, sub_eq_zero] using map_dvd (padicIntHom p R) (ap a)
  rw [← eq, psum_weier hθ le ax.axis (h.fin _), psum_weier hΞ le ax.axis (h.fin _)]
  ext b
  choose f hf using fun k : ℤ → ℤ => Subtype.val_injective.surjective_comp_right fun g : F.G => if (T.toCl g : T.LevelClassGroup ⧸ U.toSubgroup) = b then k (ν (T.toCl g)) else 0
  simp only [funext_iff, Function.comp_apply] at hf
  have t k : TestBy T (f k) (U ⊓ V) := ⟨le_inf hU hV, fun a a' m => by
    rw [← Subgroup.coe_mul, hf, hf, map_mul, inv _ _ m.2, QuotientGroup.mk_mul_of_mem _ (s := U.toSubgroup) m.1]⟩
  have key {θ : S.BoundedMeasures 𝔰} (hθ : Reduces θ) : (φ (psum j (θ.weier c (x.fin (U ⊓ V))))).snd.coeff b = mass T γ j (f (· % p)) θ x + (p : ℤ) • mass T γ j (f (· / p)) θ x := by
    rw [co, mass_eq hθ le h.over ax (t _), mass_eq hθ le h.over ax (t _), Finsupp.smul_sum, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun a _ => ?_
    simp only [smul_smul, ← add_smul, hf, toCl_out]
    split_ifs <;> simp [Int.emod_add_mul_ediv]
  obtain ⟨q, dv⟩ := AgreeMod.dvd_mass (j := j) hθ le h.over ⟨c, ax⟩ hΞ ag ⟨_, t (· / p)⟩
  rw [key hθ, key hΞ, quiet _ ⟨_, t (· % p)⟩ fun g z => ?_, eq_add_of_sub_eq dv]
  · simp [← mul_assoc, pd]
  have : (ν (T.toCl g) : ZMod p) = 0 := by simpa [e, show PadicInt.toZMod (γ' g) = 0 from z] using map_dvd PadicInt.toZMod (ap (T.toCl g))
  simp [hf, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this]

end ArtinAllFields.EisensteinLadder.TriplePole
