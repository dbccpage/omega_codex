import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Specialisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.PluckerSpace
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Specialisation.Integrality
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.TorusRestriction
open Charts Function Filter R R.Setting
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {A A' K K' : Type} [CommRing A] [CommRing A'] [Field K] [Field K']
  {L : D.Layer} {Q : Finset D.Probe} {lam : ℤ_[p]ˣ}

variable (L Q) in
def SameBlk (F F' : Forms D K) : Prop := L.Abelian → ∀ t (η : L.Gal →* K), ∃ c ≠ 0, ∀ J, ∑ g, F.blk L Q t J g * η g = c * ∑ g, F'.blk L Q t J g * η g

theorem scale {F F' : Forms D K} {w} (h : Solves L Q F lam w) (c : D.Layer → Finset D.Probe → K) (n : c L Q ≠ 0)
    (e : ∀ t J, c L Q * w L Q t (sel J) = F'.lay L Q t J) (b : SameBlk L Q F F') : Solves L Q F' lam fun L Q t => c L Q • w L Q t := by
  refine ⟨⟨fun t => (h.pluck t).smul _, e, by rw [flag, space_smul n, space_smul n]; exact h.rank⟩, ?_, fun t g a => congrArg (c L Q * ·) (h.inv t g a), ?_, ?_, ?_⟩
  all_goals simp only [space_smul n]
  · exact h.iso
  · exact fun t B le n v hv => h.pull t B le (right_ne_zero_of_smul n) v (smul_le _ _ hv)
  · intro t Q' le n J
    rw [space_smul (left_ne_zero_of_smul n)]; exact h.drop t Q' le (right_ne_zero_of_smul n) (J.imp fun _ => right_ne_zero_of_mul)
  · intro ab t η v hv J J'
    obtain ⟨c, n, e⟩ := b ab t (η ^ expOf lam L)
    have := h.block ab t η v hv J J'
    simp only [MonoidHom.pow_apply, RingHom.id_apply] at e this
    rw [e, e, mul_left_comm _ c, mul_left_comm _ c] at this
    exact mul_left_cancel₀ n this

def os (X : Option (L.Places Q ⊕ L.Places Q → Bool)) (m : List (L.Places Q ⊕ L.Places Q → L.Places Q ⊕ L.Places Q)) (w : Pair (L.Places Q) A) : A :=
  orbitSum₂ (cPl L Q) (under le_top) m (X.elim (both w) (tensor w))
theorem os_map_ringHom (f : A →+* A') (X m) (w : Pair (L.Places Q) A) : os X m (fun t => f ∘ w t) = f (os X m w) := by
  cases X <;> simp only [os, Option.elim, both_map, tensor_map, orbitSum_map]
theorem os_smul_eq_pow_mul (e : A) (X m) (w : Pair (L.Places Q) A) : os X m (fun t => e • w t) = (e * e) ^ m.length * os X m w := by
  cases X <;> simp only [os, Option.elim, both_smul, tensor_smul, orbitSum_smul_eq_pow_length_mul]
theorem os_mem_subring (S : Subring A) (X m) {w : Pair (L.Places Q) A} (h : ∀ t a, w t a ∈ S) : os X m w ∈ S := by
  cases X; exacts [orbitSum_mem_subring (fun _ => mul_mem (h _ _) (h _ _)) m, orbitSum_mem_subring (tensor_mem h _) m]

variable (A) in
theorem exists_field [IsDomain A] : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (j : A →+* K), Injective j :=
  ⟨AlgebraicClosure (FractionRing A), _, inferInstance, (algebraMap _ _).comp (algebraMap A (FractionRing A)), 
    (algebraMap (FractionRing A) (AlgebraicClosure _)).injective.comp (IsFractionRing.injective A (FractionRing A))⟩

theorem dvd_of_integral [IsDomain A] [IsIntegrallyClosed A] [Algebra A K] [FaithfulSMul A K] {x : K} (h : IsIntegral A x) {a e : A} (n : e ≠ 0)
    (k : algebraMap A K a = algebraMap A K e * x) : ∃ b, algebraMap A K b = x ∧ a = e * b := by
  have i := FaithfulSMul.algebraMap_injective A K
  have φ : FractionRing A →ₐ[A] K := IsFractionRing.liftAlgHom (g := Algebra.ofId A K) i
  have q : φ (algebraMap A _ a / algebraMap A _ e) = x := by simp [k, n]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff φ φ.injective).1 (q ▸ h))
  rw [← hb, φ.commutes] at q
  exact ⟨b, q, i (by rw [k, map_mul, q])⟩

theorem down [IsDomain A] [IsIntegrallyClosed A] [IsDomain A'] [IsIntegrallyClosed A'] (cz : CharZero A') [IsAlgClosed K] [IsAlgClosed K']
    {j : A →+* K} {j' : A' →+* K'} (hj : Injective j) (hj' : Injective j') (ρ : A →+* A') {G : D.Layer → Finset D.Probe → Prop} {F : Forms D A} (F' : Forms D A') {w}
    (h : ∀ L Q, G L Q → Solves L Q (F.map j) lam w) (e : D.Layer → Finset D.Probe → A') :
    ∃ w' : Lifts D K', ∀ L Q, G L Q → e L Q ≠ 0 → (∀ t J, ρ (F.lay L Q t J) = e L Q * F'.lay L Q t J) →
      (SameBlk L Q (F.map (j'.comp ρ)) (F'.map j') → Solves L Q (F'.map j') lam w') ∧
      ∀ X m a, j a = os X m (w L Q) → ∃ b, j' b = os X m (w' L Q) ∧ ρ a = (e L Q * e L Q) ^ m.length * b := by
  let _ := j.toAlgebra; let _ := j'.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective A K).2 hj
  have := (faithfulSMul_iff_algebraMap_injective A' K').2 hj'
  have := (RingHom.charZero_iff hj).1 ρ.charZero
  have := (RingHom.charZero_iff hj').1 cz
  obtain ⟨C, _, c, i, r, hi, ic, rc, int, -⟩ := ArtinSoluble.G.Can.MinorSpecialisation.exists_closure (K := K) (j'.comp ρ)
  have dec (L Q) := Classical.dec (G L Q)
  have this (L Q t) : ∃ W, i ∘ W = (if G L Q then 1 else 0 : K) • w L Q t := by
    split_ifs with g
    · choose W hW using fun a => int _ (isIntegral_of_isLagr ((h L Q g).isLagrangianPlucker_of_solves t) j (fun J => ⟨_, ((h L Q g).form t J).symm⟩) a)
      exact ⟨W, by rw [one_smul]; exact funext hW⟩
    · exact ⟨0, by ext; simp⟩
  choose W hW using this
  refine ⟨fun L Q t => (j' (e L Q))⁻¹ • r ∘ W L Q t, fun L Q g n he => ?_⟩
  have n' := (map_ne_zero_iff j' hj').2 n
  have s : Solves L Q (F.map (j'.comp ρ)) lam (Lifts.map W r) := by
    rw [← show r.comp c = j'.comp ρ from RingHom.ext rc]
    refine Solves.specialise (F := F.map c) hi r ?_ fun Q' _ t => ?_
    · rw [show Lifts.map W i = _ from funext₃ hW, show (F.map c).map i = F.map j from congrArg F.map (RingHom.ext ic : i.comp c = j)]
      exact scale (h L Q g) _ (by simp [g]) (by simp [g, (h L Q g).form]) fun _ _ _ => ⟨1, by simp⟩
    · rw [Lifts.map, hW]; split_ifs with g
      exacts [((h _ _ g).pluck t).smul _, ⟨by simp, by simp⟩]
  have fm (t J) : (j' (e L Q))⁻¹ * Lifts.map W r L Q t (sel J) = j' (F'.lay L Q t J) := by rw [s.form]; simp [he, n']
  refine ⟨scale s (fun L Q => (j' (e L Q))⁻¹) (inv_ne_zero n') fm, fun X m a ha => dvd_of_integral (os_mem_subring (integralClosure A' K').toSubring X m fun t =>
    isIntegral_of_isLagr ((s.isLagrangianPlucker_of_solves t).smul _) j' fun J => ⟨_, (fm t J).symm⟩) (by simp [n]) ?_⟩
  have : os X m (W L Q) = c a := hi (by simp only [← os_map_ringHom, hW, g, if_true, one_smul, ic]; exact ha.symm)
  change j' _ = j' _ * _
  rw [os_smul_eq_pow_mul, os_map_ringHom, this, rc, map_pow, ← mul_assoc, ← mul_pow, map_mul, ← mul_inv, mul_inv_cancel₀ (mul_ne_zero n' n')]; simp

theorem eventually_const [IsAlgClosed K] {I : Type} (U : Ultrafilter I) {F : Forms D K} {lam : I → _} {w : I → _}
    (h : ∀ᶠ n in U, Solves L Q F (lam n) (w n)) (t a) : ∃ c, ∀ᶠ n in U, w n L Q t a = c := by
  let W (a n) := w n L Q t a
  let f := Germ.coeRingHom (R := K) (U : Filter I)
  have eq {x y : I → K} (k : ∀ n, Solves L Q F (lam n) (w n) → Pi.evalRingHom _ n x = Pi.evalRingHom _ n y) : f x = f y := Germ.coe_eq.2 (h.mono k)
  have l : IsLagrangianPlucker (cPl L Q) (f ∘ W) := by
    refine ⟨⟨fun a i j n => eq (y := 0) fun _ h => (h.pluck t).alt a i j n, fun a b => ?_⟩, fun z => Prod.ext rfl (L.cGal_cGal _),
      fun a i j => (form_map f (gen W (a, i)) (gen W (a, j))).trans (eq (y := 0) fun n h => (form_map ..).symm.trans ((h.isLagrangianPlucker_of_solves t).iso a i j)),
      fun z => ⟨.prodCongr (.refl _) (.mulLeft (L.cGal z.2 * z.2⁻¹)), Prod.ext rfl (inv_mul_cancel_right ..), fun a => eq fun _ h => h.inv t _ a⟩⟩
    simp only [cols_comp, pluckerVector₂_map, comp_apply, ← map_pow, ← map_mul]
    exact eq fun n h => by rw [map_mul, cols, map_pluck]; exact (h.pluck t).rel a b
  let _ := (f.comp (Pi.constRingHom I K)).toAlgebra
  have : IsIntegral K (f (W a)) := isIntegral_of_isLagr l (f.comp (Pi.constRingHom I K)) (fun J => ⟨F.lay L Q t J, eq fun _ h => (h.form t J).symm⟩) a
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one K _ (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible this))
  exact ⟨c, Germ.coe_eq.1 e.symm⟩

theorem compact [IsAlgClosed K] {F : Forms D K} (P : ∀ (L : D.Layer) (Q : Finset D.Probe), Pair (L.Places Q) K → Prop)
    (h : ∀ 𝓒 : Finset (D.Layer × Finset D.Probe), ∃ (lam : ℤ_[p]ˣ) (w : Lifts D K), ¬ (p : ℤ_[p]) ∣ lam + 1 ∧
      ∀ L Q, (L, Q) ∈ 𝓒 → L.Safe → L.Splits Q → Solves L Q F lam w ∧ P L Q (w L Q)) : ∃ (lam : ℤ_[p]ˣ) (w : Lifts D K), ¬ (p : ℤ_[p]) ∣ lam + 1 ∧
      ∀ L Q, (L, Q) ∈ Set.univ → L.Safe → L.Splits Q → Solves L Q F lam w ∧ P L Q (w L Q) := by
  choose l w hl h using h
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (D.Layer × Finset D.Probe)))
  have ev {L : D.Layer} {Q} (a : L.Safe) (b : L.Splits Q) := ((eventually_ge_atTop {(L, Q)}).filter_mono hU).mono fun n m => h n L Q (m (Finset.mem_singleton_self _)) a b
  obtain ⟨lam, -, lim⟩ := isCompact_univ.ultrafilter_le_nhds (U.map l) (by simp)
  have near (k : ℕ) : ∀ᶠ n in U, ∀ x : ℤ_[p], (p : ℤ_[p]) ^ k ∣ l n - x ↔ (p : ℤ_[p]) ^ k ∣ lam - x :=
    (((Units.continuous_val.tendsto lam).comp lim).eventually (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 (NeZero.pos p)) (-k)))).mono fun n h x =>
      dvd_iff_dvd_of_dvd_sub (by rwa [sub_sub_sub_cancel_right, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm])
  choose! W hW using fun L Q a b => eventually_const U ((@ev L Q a b).mono fun _ => (·.1))
  simp only [← eventually_all (ι := _ → _), ← eventually_all (ι := Bool), ← funext_iff] at hW
  refine ⟨lam, W, (near 1).exists.elim fun n e => by simpa [hl] using e (-1), fun L Q _ a b => ?_⟩
  have all := (ev a b).and (hW L Q a b)
  obtain ⟨n, ⟨⟨s, r⟩, e⟩, k⟩ := (all.and (near (L.exists_exponent.choose + 1))).exists
  refine ⟨⟨e ▸ s.1, e ▸ s.iso, e ▸ s.inv, fun t B le => ?_, fun t Q' le => ?_, ?_⟩, e ▸ r⟩
  · obtain ⟨n, ⟨s, e⟩, k⟩ := (all.and (hW B Q (a.mono le) (b.mono le))).exists
    rw [← e, ← k]; exact s.1.pull t B le
  · obtain ⟨n, ⟨s, e⟩, k⟩ := (all.and (hW L Q' a (b.subset le))).exists
    rw [← e, ← k]; exact s.1.drop t Q' le
  · have : expOf (l n) L = expOf lam L := by simp only [expOf, Relabel.exp, k]
    simpa only [HasBlock, this, e] using s.block
end ArtinSoluble.L.LagrangianBundles.TorusRestriction
