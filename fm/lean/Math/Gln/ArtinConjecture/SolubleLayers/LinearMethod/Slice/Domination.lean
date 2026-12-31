import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.DominantTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.AnticyclotomicRestriction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.EulerFactors.Twist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ArtinFormalism
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

namespace SliceDominantTwists
variable {K K' : Type} [Field K] [Field K'] {y : Gen X} {L : Fld D} {b : Bool} {W : ι → PlaceAboveAuxiliaryPrime D}

theorem good_frob {w : Place p} {φ} (h : D.Good w) (f : w.IsFrob L.U φ) : D.IsNontrivialInGamma φ := ⟨L.le_K f.1, fun e => by
  obtain ⟨g, m, k⟩ := h.2
  obtain ⟨n, n0, -, hn⟩ := L.U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite g
  obtain ⟨y, hy, q⟩ := f.D_le (H := D.toΓ.toMonoidHom.ker.map (Subgroup.subtype _))
    (D.K.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage D.toΓ.continuous))
    (fun x hx => ⟨⟨x, L.le_K hx.2⟩, toTor_inertia h.1 hx.1, rfl⟩) ⟨_, e, rfl⟩ ⟨pow_mem m n, hn⟩
  exact (q ▸ (D.goodElt_pow k.1 n0.ne').2 k).2 hy⟩

theorem H_ne (hM : M.Laws) (y : Gen X) {w} (n : w ∉ D.pR) (t) : (M.sys t b L).H w ≠ 0 := fun z => by
  obtain ⟨j, i⟩ : ∃ j : X.Λ →+* y.Ω, Injective j := ⟨y.V.inc.comp y.x.tw.coef, Subtype.val_injective.comp y.injective⟩
  obtain ⟨α, e⟩ := exists_roots p (P := (X.H w).map j) (Polynomial.natDegree_map_le.trans (hM.H_natDegree w n)) (by simp [hM.H_coeff_zero w n])
  have k := hM.roots L w n _ j (α ∘ (ZMod.finEquiv p).symm) i (e.trans ((ZMod.finEquiv p).symm.toEquiv.prod_comp _).symm)
  have z : (M.H L w).eval 0 = 0 := by simpa [Meas.sys, R.Setting.eulerPoly] using congrArg (·.eval 0) z
  simpa [Polynomial.eval_prod, z] using congrArg (·.eval 0) k

theorem eval_mul_ne {A : Type} [CommRing A] [IsDomain A] [IsDomain O] (f : A →+* O) {x u : O} {n} (n0 : 0 < n) (hu : u ^ n = 1) (hx : IsUnit x)
    (h : ∀ P : Polynomial A, P.coeff 0 ≠ 0 → P.eval₂ f x ≠ 0) {P : Polynomial A} (nz : P ≠ 0) : P.eval₂ f (x * u) ≠ 0 := fun z => by
  let _ := f.toAlgebra
  have := IsAlgebraic.pow (R := A) (a := x * u) ⟨P, nz, z⟩ n
  rw [mul_pow, hu, mul_one] at this
  obtain ⟨Q, a, b⟩ := (this.of_pow n0).exists_nonzero_coeff_and_aeval_eq_zero hx.mem_nonZeroDivisors
  exact h Q a b

theorem val_map {x : Pt X O} {η} (h : At b L x η W) (j : O →+* O') (t) :
    (M.sys t b L).val ((x.map j).to L (j ∘ η)) = j ((M.sys t b L).val (x.to L η)) :=
  (congrArg (M.sys t b L).val (KuriharaNumbers.BoundaryTwist.mul_map (x := x.tw.res L.le_K) h.fin j)).symm

theorem val_raise_ne (hM : M.Laws) {S η T t} (c : y.Covers S) (h : At b L y.x η W) (le : y.x.T ≤ T) (n : (M.sys t b L).val (y.x.to L η) ≠ 0) :
    (M.sys t b L).val ((y.x.raise le).to L η) ≠ 0 := by
  have pR : D.pR ⊆ (y.x.to L η).T.S := Set.union_subset y.x.T.lv.level.pPlaces_subset y.x.T.R_subset
  have fin : (y.x.tw.res L.le_K).T.IsFin η := h.fin
  have e : (y.x.raise le).to L η = _ := (congrArg (KuriharaNumbers.BoundaryTwist.mul · η) (SliceEulerFactors.raise_res y.x.tw (T := T.lv) L.le_K le)).trans (KuriharaNumbers.BoundaryTwist.mul_raise fin _).symm
  rw [e, ((hM.normRel t b L h.branch).mono pR).val_raise (T := T.lv.res L.le_K) le]
  refine mul_ne_zero (ne_zero_of_map (f := y.V.inc) (System.isUnit_eul _ (y.V.inc.comp (y.x.to L η).iwasawaTwist) fun w m φ f => ?_).ne_zero) n
  refine ((map_ne_zero_iff y.V.inc Subtype.val_injective).2 ((Polynomial.hom_eval₂ ..).trans_ne ?_)).isUnit
  change ((M.sys t b L).H w).eval₂ (y.x.to L η).coef ((y.x.to L η).ch φ) ≠ 0
  rw [KuriharaNumbers.BoundaryTwist.coef_mul fin, show (y.x.to L η).ch φ = _ from (KuriharaNumbers.BoundaryTwist.isMul fin).ch φ f.1, SliceEulerFactors.coef_res, SliceEulerFactors.twistCharacter_res _ _ f.1]
  obtain ⟨ν, k, a, e⟩ := fin
  exact eval_mul_ne _ (NeZero.pos (p ^ k)) (by rw [← e φ f.1]; exact DFunLike.congr_fun a _) ((Iwasawa.univChar X.Λ _ _).isUnit.map y.x.tw.iwasawaTwist)
    (fun _ => eval_ne c (good_frob (T.good w m.1 fun k => m.2 (pR (.inl k))) f)) (H_ne hM y (m.2 ∘ @pR w) t)

variable (p K) in
def μ : Submonoid K where
  carrier := {u | ∃ k : ℕ, u ^ p ^ k = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨k + l, by rw [mul_pow, pow_add, pow_mul, a, pow_mul', b]; simp⟩
theorem μ_pow (u : μ p K) : ∃ n > 0, u ^ n = 1 := u.2.elim fun k h => ⟨p ^ k, NeZero.pos _, Subtype.ext h⟩

theorem exists_char {A : Type} [CommRing A] (y : Gen X) (f : A →+* y.Ω) (f' : A →+* K') (χ : μ p K →* K') (h : ∀ a, f a = 0 → f' a = 0) :
    ∃ (ε : μ p K →* y.V.O) (S : G.TwistRankBound.Sp y.Ω K') (_ : IsLocalRing S.A) (g : A →+* S.A) (ψ : μ p K →* S.A),
      S.i.comp g = f ∧ S.f.comp g = f' ∧ S.i ∘ ψ = y.V.inc ∘ ε ∧ S.f ∘ ψ = χ := by
  have := integral_monoid (A := A) (μ_pow (p := p) (K := K))
  obtain ⟨F, a, k⟩ := exists_extend f (MonoidAlgebra.liftNCRingHom f' χ fun _ _ => .all _ _) (by simpa using h)
  obtain ⟨S, l, g, rfl, e⟩ := exists_common_localRing_of_dominates _ _ k
  let ψ := g.toMonoidHom.comp (MonoidAlgebra.of A _)
  exact ⟨(S.i.toMonoidHom.comp ψ).codRestrict y.V.O fun u => (μ_pow u).elim fun n h => (y.V.O.valuation_le_one_iff _).1 ((pow_le_one_iff h.1.ne').1
    (by rw [← map_pow, ← map_pow, h.2, map_one, map_one])), S, l, g.comp (algebraMap _ _), ψ, a,
    RingHom.ext fun _ => (RingHom.congr_fun e _).trans (by simp), rfl, funext fun _ => (RingHom.congr_fun e _).trans (by simp)⟩

theorem step (hM : M.Laws) (S : G.TwistRankBound.Sp K K') [IsLocalRing S.A] {T : SliceModulus D} {g : KuriharaNumbers.Rg D.B X.Λ T.lv →+* S.A} {ν : 𝔾 p → S.A} {f f' η η' t}
    (e : S.i.comp g = f) (e' : S.f.comp g = f') (k : S.i ∘ ν = η) (k' : S.f ∘ ν = η') (fin : (T.lv.res L.le_K).IsFin ν) (one : ∀ g, η' g = 1 → ν g = 1)
    (h : At b L ⟨T, f⟩ η W) (n : Pt.Near ⟨T, f'⟩) (v : (M.sys t b L).val (Pt.to ⟨T, f'⟩ L η') ≠ 0) :
    (M.sys t b L).val (Pt.to ⟨T, f⟩ L η) ≠ 0 ∧ ∀ J, S.R (M.A t b L ⟨T, f⟩ η W J) (M.A t b L ⟨T, f'⟩ η' W J) := by
  subst e e' k k'
  have h : At b L ⟨T, g⟩ ν W := { h with fin, thru := fun i => S.inj ((h.thru i).trans S.i.map_one.symm) }
  have n : Pt.Near ⟨T, g⟩ := fun a m => S.unit _ (n a m).ne_zero
  have u := S.unit _ ((val_map (M := M) h S.f t).symm.trans_ne v)
  exact ⟨(val_map h S.i t).trans_ne (u.map _).ne_zero, fun J =>
    ⟨_, congrFun (hM.A_map n h t u S.i fun _ => (map_eq_one_iff _ S.inj).1).symm J, congrFun (hM.A_map n h t u S.f fun _ => one _).symm J⟩⟩
end SliceDominantTwists

set_option maxHeartbeats 800000 in
theorem Meas.Laws.eventually_spec (hM : M.Laws) {Ω : Type} [Field Ω] [CharZero Ω] {x₀ : Pt X Ω} (a : x₀.Anti) (n : x₀.Near) :
    ∀ᶠ y in big X, ∃ ε : Ω → y.V.O, ε 1 = 1 ∧
      (∀ (k : ℕ) u v, u ^ p ^ k = 1 → v ^ p ^ k = 1 → ε (u * v) = ε u * ε v ∧ (ε u = ε v → u = v)) ∧
      ∃ S : G.TwistRankBound.Sp y.Ω Ω, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] t b L η (W : ι → PlaceAboveAuxiliaryPrime D), At b L x₀ η W →
        (∀ i, y.x.tw.ch (W i).1.φ = 1) → (M.sys t b L).val (x₀.to L η) ≠ 0 →
        At b L y.x (ε ∘ η) W ∧ ∀ J, S.R (M.A t b L (y.x.map y.V.inc) (y.V.inc ∘ ε ∘ η) W J) (M.A t b L x₀ η W J) := by
  obtain ⟨T, f⟩ := x₀
  obtain ⟨S, a⟩ := a
  obtain ⟨z, rfl, fr, c⟩ := SliceDominantTwists.exists_generic X (T := T) a.1
  refine eventually_big.2 ⟨S, z.x.T, fun y d le => ?_⟩
  obtain ⟨ε₁, S₁, _, g₁, ψ₁, a₁, b₁, c₁, d₁⟩ := SliceDominantTwists.exists_char z (z.V.inc.comp z.x.f) f (SliceDominantTwists.μ p Ω).subtype fun r e => SliceDominantTwists.From.ker a c r (Subtype.ext e)
  obtain ⟨ε, S₂, _, g₂, ψ₂, a₂, b₂, c₂, d₂⟩ := SliceDominantTwists.exists_char y (y.V.inc.comp y.x.f) (z.V.inc.comp (z.x.raise le).f) (z.V.inc.toMonoidHom.comp ε₁)
    fun r e => congrArg z.V.inc ((fr.raise le).ker d r (Subtype.ext e))
  obtain ⟨U, tr⟩ := SliceDominantTwists.specialisation_trans S₂ S₁
  have r₁ (u) : S₁.R (z.V.inc (ε₁ u)) u := ⟨_, congrFun c₁ u, congrFun d₁ u⟩
  have r (u) : U.R (y.V.inc (ε u)) u := tr ⟨_, congrFun c₂ u, congrFun d₂ u⟩ (r₁ u)
  obtain ⟨s, hs⟩ : ∃ s : Ω → SliceDominantTwists.μ p Ω, ∀ {u k} (h : u ^ p ^ k = 1), s u = ⟨u, k, h⟩ :=
    (SliceDominantTwists.μ p Ω).subtype_injective.hasLeftInverse.imp fun _ e u k h => e ⟨u, k, h⟩
  refine ⟨fun u => ε (s u), (congrArg ε (hs (one_pow (p ^ 0)))).trans ε.map_one, fun k u v i j => ?_, U, fun ι _ _ t b L η W h th v => ?_⟩
  · simp only [hs i, hs j, @hs (u * v) k (by simp [mul_pow, i, j]), ← map_mul]
    exact ⟨rfl, fun e => (r _).unique (r _) (congrArg _ e)⟩
  obtain ⟨ν, k, pw, e⟩ := h.fin
  replace pw (g) : ν g ^ p ^ k = 1 := DFunLike.congr_fun pw g
  have fin {O : Type} [CommRing O] (χ : SliceDominantTwists.μ p Ω →* O) : (z.x.T.lv.res L.le_K).IsFin (χ ∘ s ∘ η) :=
    ⟨χ.comp (ν.codRestrict _ fun g => ⟨k, pw g⟩), k, MonoidHom.ext fun g => (χ.map_pow _ _).symm.trans ((congrArg χ (Subtype.ext (pw g))).trans χ.map_one),
      fun g m => by simp only [comp_apply, ← e g m, hs (pw _)]; rfl⟩
  have eq (g) (m : g ∈ L.U) : ((SliceDominantTwists.μ p Ω).subtype ∘ s ∘ η) g = η g := by simp only [comp_apply, ← e g m, hs (pw _)]; rfl
  have le' : z.x.T.lv.res L.le_K ≤ y.x.T.lv.res L.le_K := le
  have hz : At b L z.x (ε₁ ∘ s ∘ η) W := { h with fin := fin _, thru := fun i => Pt.Anti.thru ⟨S, fr⟩ {(W i).1} _ (by simp) }
  have hy : At b L y.x (ε ∘ s ∘ η) W := { hz.raise le with fin := (fin _).mono le', thru := th }
  obtain ⟨v, R₁⟩ := SliceDominantTwists.step hM S₁ (t := t) (ν := ψ₁ ∘ s ∘ η) a₁ b₁ (congrArg (· ∘ s ∘ η) c₁) (congrArg (· ∘ s ∘ η) d₁) (fin _)
    (fun g e => (congrArg ψ₁ (Subtype.ext e)).trans ψ₁.map_one) (hz.map z.V.inc) n ((congrArg _ (KuriharaNumbers.BoundaryTwist.mul_congr _ eq)).trans_ne v)
  replace v := (SliceDominantTwists.val_map (hz.raise le) z.V.inc t).trans_ne ((map_ne_zero_iff z.V.inc Subtype.val_injective).2
    (SliceDominantTwists.val_raise_ne hM c hz le (ne_zero_of_map ((SliceDominantTwists.val_map hz z.V.inc t).symm.trans_ne v))))
  obtain ⟨-, R₂⟩ := SliceDominantTwists.step hM S₂ (t := t) (ν := ψ₂ ∘ s ∘ η) a₂ b₂ (congrArg (· ∘ s ∘ η) c₂) (congrArg (· ∘ s ∘ η) d₂) ((fin _).mono le')
    (fun g e => (congrArg ψ₂ (Subtype.ext ((r₁ _).unique .one e))).trans ψ₂.map_one) (hy.map y.V.inc) (fun a m => ((z.raise le).near a m).map z.V.inc) v
  exact ⟨hy, fun J => tr (R₂ J) ((congrArg₂ (fun a b : Finset ι → _ => S₁.R (a J) (b J))
    (hM.A_raise (x := z.x.map z.V.inc) (fun a m => (z.near a m).map z.V.inc) (hz.map _) t le v.isUnit)
    (hM.A_congr n h t eq fun _ => ⟨rfl, Place.mem_prime_self _ _⟩).symm).mpr (R₁ J))⟩

end ArtinSoluble.L.SliceTheory
