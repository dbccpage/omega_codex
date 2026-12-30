import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.TaylorIntegrals
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.EulerFactor
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.GoodRatio
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Taylor.OrderBound
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} [Fact (7 ≤ p)]
  {𝔜 : Chain O A} {P : Pt S N B} {i : Fin D.N} {b : ℤ}
open IsLocalRing
open Iwasawa (push)
open An.MeasureTaylorSeries (tay more small_𝕆)
local notation "𝐙" => Multiplicative ℤ_[p]
set_option maxHeartbeats 600000

section
variable {E : Scal O} {R : ArtinLocalAlgebra E.κ} {G H Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [Algebra O Λ] (y : Tay E Λ R) [IsLocalHom y.pt] (π : H →ₜ* G × Multiplicative ℤ_[p]) (ν : Multiplicative ℤ_[p] →* R) {m : ℕ}
set_option maxHeartbeats 300000

theorem nil_of {a b : R} (h : R.r a = R.r b) : IsNilpotent (a - b) := by
  have : IsArtinianRing R := .of_finite E.κ R
  rw [Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal]
  exact fun u => (u.map R.r).ne_zero (by rw [map_sub, h, sub_self])

structure Comb (θ : Meas R H) (ξ : H →ₜ* 𝐙) (m : ℕ) (r : ℕ → R) (d : ℕ → MC.𝔸 Λ G) : Prop where
  eq : ∀ ψ : G →* R, IsCont E.Λ ψ → integ θ (dv ξ (ψ.coprod ν ∘ π)) = ∑ k ∈ .range m, r k • integ (y.f ∘ meas (d k)) ψ

variable {ν} (cν : IsCont E.Λ ν) {β : Λ} (hβ : algebraMap Λ (𝕆 Λ) β - 1 ∈ maximalIdeal _) (Θ : MC.𝔸 Λ H)

theorem smul_comb {R W : Type} [CommRing R] [AddCommMonoid W] [Module R W] (q : R) (r : ℕ → R) (v : ℕ → W) :
    q • ∑ k ∈ .range m, r k • v k = ∑ k ∈ .range m, (q * r k) • v k := by simp only [Finset.smul_sum, smul_smul]

include cν in
theorem comb_smul {ξ r d} (h : Comb y π ν (y.f ∘ meas Θ) ξ m r d) (q : R) : Comb y π ν (q • y.f ∘ meas Θ) ξ m (q * r ·) d := ⟨fun ψ c =>
  ((int_smul (p := p) (y.isMeas Θ) (isCont_derivative (F := ψ.coprod ν ∘ π) ξ ((cont_cop c cν).comp (map_continuous π))) q).2.trans (congrArg (q • ·) (h.eq ψ c))).trans
    (smul_comb q r fun k => integ (y.f ∘ meas (d k)) ψ)⟩

include cν in
theorem comb_den (nil : (ν (.ofAdd 1) - y.f β) ^ m = 0) {l : H →ₜ* 𝐙} (la : ∀ g, l g = (π g).2) :
    Comb y π ν (y.f ∘ meas Θ) l m (fun k => ν (.ofAdd 1) * (k + 1) * (ν (.ofAdd 1) - y.f β) ^ k) fun k => (tay p G hβ (push _ π Θ)).coeff (k + 1) := ⟨fun ψ c =>
  (int_push y (isCont_derivative (.snd G 𝐙) (cont_cop c cν)) π (dv l (ψ.coprod ν ∘ π)) (fun g => by simp [dv, la]) Θ).symm.trans (int_tay hβ y c cν nil (push _ π Θ)).2⟩

include cν in
theorem comb_num (nil : (ν (.ofAdd 1) - y.f β) ^ m = 0) (h₁ : algebraMap Λ (𝕆 Λ) 1 - 1 ∈ maximalIdeal _) (ξ : H →ₜ* 𝐙) :
    Comb y π ν (y.f ∘ meas Θ) ξ m ((ν (.ofAdd 1) - y.f β) ^ ·) fun k => (tay p G hβ ((tay p (G × 𝐙) h₁ (push _ (π.prod ξ) Θ)).coeff 1)).coeff k := ⟨fun _ c =>
  (int_der y (cont_cop c cν) h₁ π ξ Θ).trans (int_tay hβ y c cν nil ((tay p (G × 𝐙) h₁ (push _ (π.prod ξ) Θ)).coeff 1)).1⟩

theorem unit_tw {ψ η : G →* R} {η' : G →* Λˣ} (sm : ∀ g, (η' g).1 - 1 ∈ maximalIdeal Λ) (cψ : IsCont E.Λ ψ) (cη : IsCont E.Λ η) (hη : ∀ g, y.f (η' g) = η g ∧ y.pt (η' g) = 1)
    (d : MC.𝔸 Λ G) (u : IsUnit (integ (y.f ∘ meas d) ψ)) : IsUnit (integ (y.f ∘ meas (MC.tw η' d)) ψ) :=
  (congrArg IsUnit (int_tw sm y cψ cη (fun g => (hη g).1) d)).mp <|
    (GenericTwists.isUnit_congr (K := ⇑(ψ * η)) (y.isMeas d) (cψ.mul cη) cψ fun g => by rw [MonoidHom.mul_apply, map_mul, ← (hη g).1, y.res, (hη g).2, map_one, mul_one]).2 u
end

section
set_option maxHeartbeats 500000
variable {σ : Site k u} (c : Test σ P i b) {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]

variable (𝔈) in
def Quo (out : Λ → R) (Θ' Θ : MC.𝔸 Λ σ.𝒯.G) : Prop := ∃ F, OrdinaryEigenvalueData.CoordinatesMem (c.𝓡 𝔈) F ∧ ∀ᶠ χ in σ.generic,
  F χ * (integ (E := N.E) (out ∘ meas Θ') fun g => algebraMap O R (χ g)) = integ (E := N.E) (out ∘ meas Θ) fun g => algebraMap O R (χ g)

theorem exists_psi {a : CommonLineData N σ} {τ : Line k S} (on : a.MatchesLineData τ) (one : a.r.φ (a.T.toCl a.g) = 1) {Q : Polynomial R} (s : Simple (E := N.E) Q a.α) {π : τ.T'.LevelClassGroup →ₜ* σ.𝒯.G × 𝐙}
    (tw : ∀ {M : Type} [Monoid M] (χ : σ.𝒯.G →* M) g, a.tw τ.T' χ g = χ (π g).1) {ν : 𝐙 →* R} (hν : ∀ g, τ.twist (E := N.E) 1 Q a.α g = ν (π g).2) (θ : Meas R τ.T'.LevelClassGroup) (η : σ.𝒯.G →* R)
    (χ : σ.𝒯.G →* Oˣ) (l : Line.IsSmall χ) : ∃ ψ : σ.𝒯.G →* R, IsCont N.E.Λ ψ ∧ (fun g => algebraMap O R (χ g)) = ψ ∧
    τ.der (E := N.E) (a.tw τ.T χ) θ Q a.α τ.lam = integ (E := N.E) θ (dv (E := N.E) τ.lam (ψ.coprod ν ∘ π)) ∧
    a.ratio τ η θ Q χ = integ (E := N.E) θ (dv (E := N.E) τ.ξ ((ψ * η).coprod ν ∘ π)) * Ring.inverse (integ (E := N.E) θ (dv (E := N.E) τ.lam ((ψ * η).coprod ν ∘ π))) := by
  obtain ⟨ψ, e⟩ : ∃ ψ : σ.𝒯.G →* R, ∀ g, algebraMap O R (χ g) = ψ g := ⟨(algebraMap O R).toMonoidHom.comp ((Units.coeHom O).comp χ), fun _ => rfl⟩
  have t := (GenericTwists.twist_eq on one s).2 χ l
  simp only [hν, tw, e, mul_comm (ν _)] at t
  refine ⟨ψ, by rw [← show _ = ⇑ψ from funext e]; exact GenericTwists.isCont_twist (p := p) (E := N.E) (R := R) l, funext e, ?_⟩
  unfold dv
  simp only [CommonLineData.ratio, Line.der, t, tw, Function.comp_apply, MonoidHom.coprod_apply, MonoidHom.mul_apply, mul_right_comm _ (ν _) (η _), and_self]

theorem good_comb (ok : Ok C k) [Algebra O Λ] (y : Tay N.E Λ R) [IsLocalHom y.pt] {a : CommonLineData N σ} {τ : Line k S} (on : a.MatchesLineData τ) (one : a.r.φ (a.T.toCl a.g) = 1)
    {Q : Polynomial R} (s : Simple (E := N.E) Q a.α) {π : τ.T'.LevelClassGroup →ₜ* σ.𝒯.G × 𝐙}
    (tw : ∀ {M : Type} [Monoid M] (χ : σ.𝒯.G →* M) g, a.tw τ.T' χ g = χ (π g).1) {ν : 𝐙 →* R} (hν : ∀ g, τ.twist (E := N.E) 1 Q a.α g = ν (π g).2)
    {η : σ.𝒯.G →* R} {η' : σ.𝒯.G →* Λˣ} (sm : ∀ g, (η' g).1 - 1 ∈ maximalIdeal Λ) (cη : IsCont N.E.Λ η) (hη : ∀ g, y.f (η' g) = η g ∧ y.pt (η' g) = 1)
    {θ m r r' d d'} (num : Comb y π ν θ τ.ξ (m + 1) r' d') (den : Comb y π ν θ τ.lam (m + 1) r d) (u₀ : IsUnit (r 0)) (n₀ : ∀ k, IsNilpotent (r (k + 1)))
    {I} (gen : I ∈ σ.generic) (un : ∀ χ ∈ I, Line.IsSmall χ ∧ IsUnit (integ (y.f ∘ meas (d 0)) fun g => algebraMap O R (χ g)))
    (h : ∀ j, Quo 𝔈 c y.f (MC.tw η' (d 0)) (MC.tw η' (d j))) (h' : ∀ j, Quo 𝔈 c y.f (MC.tw η' (d 0)) (MC.tw η' (d' j))) :
    (∀ χ ∈ I, IsUnit (τ.der (E := N.E) (a.tw τ.T χ) θ Q a.α τ.lam)) ∧ OrdinaryEigenvalueData.CoordinatesMem (c.𝓡 𝔈) (a.ratio τ η θ Q) := by
  obtain ⟨𝒢, mem, germ⟩ := exists_ring R 𝔈 c ok
  obtain ⟨J, hJ⟩ : ∃ J : MC.𝔸 Λ σ.𝒯.G → (σ.𝒯.G →* Oˣ) → R ⊗[N.E.κ] N.E.W, ∀ d χ, J d χ = integ (E := N.E) (y.f ∘ meas (MC.tw η' d)) fun g => algebraMap O R (χ g) := ⟨_, fun _ _ => rfl⟩
  have quo (Θ' Θ) (h : Quo 𝔈 c y.f (MC.tw η' Θ') (MC.tw η' Θ)) : ∃ F : 𝒢, ∀ᶠ χ in σ.generic, F.1 χ * J Θ' χ = J Θ χ := by
    obtain ⟨F, m, h⟩ := h
    exact ⟨⟨F, (mem F).2 m⟩, by simpa only [hJ] using h⟩
  have key (χ) (i : χ ∈ I) : IsUnit (τ.der (E := N.E) (a.tw τ.T χ) θ Q a.α τ.lam) ∧ IsUnit (J (d 0) χ) ∧
      a.ratio τ η θ Q χ = (∑ k ∈ .range (m + 1), r' k • J (d' k) χ) * Ring.inverse (∑ k ∈ .range (m + 1), r k • J (d k) χ) := by
    obtain ⟨l, u⟩ := un χ i
    obtain ⟨ψ, cψ, e, t, t'⟩ := exists_psi on one s tw hν θ η χ l
    rw [e] at u
    simp only [hJ, e, t, t', den.eq ψ cψ, den.eq (ψ * η) (cψ.mul cη), num.eq (ψ * η) (cψ.mul cη), int_tw sm y cψ cη fun g => (hη g).1, and_true]
    refine ⟨?_, unit_tw y sm cψ cη hη _ u⟩
    obtain ⟨v, hv⟩ : ∃ v : ℕ → R ⊗[N.E.κ] N.E.W, ∀ k, integ (E := N.E) (y.f ∘ meas (d k)) ψ = v k := ⟨_, fun _ => rfl⟩
    simp only [hv] at u ⊢
    exact unit_sum v u r u₀ n₀ m
  obtain ⟨F, g, eq⟩ := good_ratio 𝒢 (a := fun j => J (d' j)) (b := fun j => J (d j)) (fun j => quo _ _ (h' j)) (fun j => quo _ _ (h j))
    (eventually_of_mem gen fun χ i => (key χ i).2.1) r' r u₀ n₀ m
  exact ⟨fun χ i => (key χ i).1, (mem _).1 (germ F g _ (eq.trans (eventually_of_mem gen fun χ i => (key χ i).2.2.symm)))⟩

theorem good_of (ok : Ok C k) [Algebra O Λ] (y : Tay N.E Λ R) [IsLocalHom y.pt] {a : CommonLineData N σ} {τ : Line k S} (on : a.MatchesLineData τ) (one : a.r.φ (a.T.toCl a.g) = 1)
    {x : Tay N.E (PlainUniversalRingEmpty O D n) R} (s : Simple (E := N.E) (x.sol.dat.Q τ.q) a.α) {π : τ.T'.LevelClassGroup →ₜ* σ.𝒯.G × 𝐙} (hπ : ∀ g, π (τ.T'.toCl g) = (a.r.φ.prod a.lam) (a.T.toCl g))
    {β : Λ} (hβ : algebraMap Λ (𝕆 Λ) β - 1 ∈ maximalIdeal _) (h₁ : algebraMap Λ (𝕆 Λ) 1 - 1 ∈ maximalIdeal _) (rt : R.r (y.f β) = if k.dual then a.α.1 else a.α.1⁻¹)
    {η : σ.𝒯.G →* R} {η' : σ.𝒯.G →* Λˣ} (sm : ∀ g, (η' g).1 - 1 ∈ maximalIdeal Λ) (cη : IsCont N.E.Λ η) (hη : ∀ g, y.f (η' g) = η g ∧ y.pt (η' g) = 1) (Θ : MC.𝔸 Λ τ.T'.LevelClassGroup) {q : R} (uq : IsUnit q)
    {I} (gen : I ∈ σ.generic) (un : ∀ χ ∈ I, Line.IsSmall χ ∧ IsUnit (integ (y.f ∘ meas ((tay p _ hβ (push _ π Θ)).coeff 1)) fun g => algebraMap O R (χ g)))
    (h : ∀ Θ' ∈ ({push _ π Θ, (tay p _ h₁ (push _ (π.prod τ.ξ) Θ)).coeff 1} : Set _), ∀ j,
      Quo 𝔈 c y.f (MC.tw η' ((tay p _ hβ (push _ π Θ)).coeff 1)) (MC.tw η' ((tay p σ.𝒯.G hβ Θ').coeff j))) : a.Good 𝔈 τ c I x η (q • y.f ∘ meas Θ) := by
  obtain ⟨ν, cν, res, hν⟩ := exists_nu τ s
  have nl := nil_of (E := N.E) (res.trans rt.symm)
  obtain ⟨m, nil⟩ := id nl
  replace nil := pow_eq_zero_of_le (Nat.le_add_right m 1) nil
  have su : Function.Surjective τ.T'.toCl := fun g => ⟨_, τ.T'.toCl_out g⟩
  replace hπ (g) : π (τ.T'.toCl g) = (a.r.φ (a.T.toCl g), a.lam (a.T.toCl g)) := hπ g
  have tw {M : Type} [Monoid M] (χ : σ.𝒯.G →* M) : ∀ g, a.tw τ.T' χ g = χ (π g).1 := su.forall.2 fun g => by simp only [GenericTwists.tw_toCl (on.T.ge.trans τ.le'.le), hπ]
  have la : ∀ g, τ.lam g = (π g).2 := su.forall.2 fun g => by simp only [on.lam, hπ]
  have num := comb_smul y π cν Θ (comb_num y π cν hβ Θ nil h₁ τ.ξ) q
  have den := comb_smul y π cν Θ (comb_den y π cν hβ Θ nil la) q
  have := good_comb (𝔈 := 𝔈) c ok y on one s tw (fun g => (hν g).trans (congrArg ν (la g))) sm cη hη num den (uq.mul (by simpa using (Group.isUnit (.ofAdd 1 : 𝐙)).map ν))
    (fun j => (Commute.all ..).isNilpotent_mul_left ((Commute.all ..).isNilpotent_mul_left (nl.pow_succ j))) gen
  simp only [Nat.zero_add] at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at h
  replace := this un (fun j => h.1 (j + 1)) h.2
  exact ⟨Submodule.smul_mem _ q (y.isMeas Θ), this.1, this.2⟩

theorem exists_tay {E : Scal O} {R : ArtinLocalAlgebra E.κ} [Algebra E.Λ Λ] [Module.Finite E.Λ Λ] (out : Λ →ₐ[E.Λ] R) (e : Λ →+* E.Λ) [l : IsLocalHom e] (nil : ∀ a, IsNilpotent (a - algebraMap _ Λ (e a))) :
    IsLocalHom (algebraMap E.Λ Λ) ∧ ∃ (_ : Algebra O Λ) (y : Tay E Λ R), IsLocalHom y.pt ∧ ⇑y.f = out ∧ ⇑y.pt = e := by
  have res (a) : R.r (out a) = algebraMap _ _ (e a) := by simpa [sub_eq_zero, IsScalarTower.algebraMap_apply E.Λ E.κ R] using (((nil a).map out).map R.r).eq_zero
  have sec (a) : e (algebraMap E.Λ Λ a) = a := FaithfulSMul.algebraMap_injective E.Λ E.κ (by rw [← res]; simp [IsScalarTower.algebraMap_apply E.Λ E.κ R])
  let _ := Algebra.compHom Λ (algebraMap O E.Λ)
  exact ⟨⟨fun a u => sec a ▸ u.map e⟩, ‹_›, ⟨⟨out, fun _ => out.commutes _⟩, ⟨e, fun _ => sec _⟩, res, _, Submodule.fg_range out.toLinearMap, fun a => ⟨a, rfl⟩⟩, ⟨l.1⟩, rfl, rfl⟩

theorem cont_out {E : Scal O} {R : ArtinLocalAlgebra E.κ} [Algebra E.Λ Λ] [Module.Finite E.Λ Λ] (out : Λ →ₐ[E.Λ] R) {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {η : G →* Λˣ}
    (sm : ∀ g, (η g).1 - 1 ∈ maximalIdeal Λ) : IsCont E.Λ fun g => out (η g) := by
  obtain ⟨ι, _, r, l, -, e⟩ := GenericTwists.exists_coords out.toLinearMap
  replace e (x) : out x = _ := e x
  obtain ⟨M, -, -, ct⟩ := GenericTwists.isCont_small (p := p) sm
  refine ⟨.span _ (.range r), Submodule.fg_span (Set.finite_range r), fun g => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (e _).symm⟩, fun n g => ?_⟩
  choose m h using fun j => GenericTwists.form_cont (l j) n
  filter_upwards [eventually_all.2 fun j => ct (m j) g] with g' k
  simp only [ringJacobson_eq_maximalIdeal] at k ⊢
  rw [← map_sub, e]
  exact sum_mem fun j _ => Submodule.smul_mem_smul (h j _ (Ideal.mul_le_inf (k j)).1) (Submodule.subset_span ⟨j, rfl⟩)
end

theorem wts_strictAnti {j : ℤ} (h : n = 2 * D.b ∨ n = 2 * D.b + 2 * D.b + 1 ∧ 2 * D.h 0 < |j|) : StrictAnti (twistedWeights₂ D n j) := fun a b l => by
  have hN : D.N = 2 * D.b + 1 := rfl
  have κ : (0 : ℤ) < D.κ := Nat.cast_pos.2 D.κ_pos
  have e (i : Fin (n + 1)) : D.h (Fin.ofNat _ i) = D.κ * (D.b - (if i.1 < D.N then i.1 else i.1 - D.N : ℕ)) := congrArg (fun i : ℕ => (D.κ * (D.b - i) : ℤ)) <| by
    split_ifs with h; exacts [Nat.mod_eq_of_lt h, (Nat.mod_eq_sub_mod (not_lt.1 h)).trans (Nat.mod_eq_of_lt (by omega))]
  replace l : a.1 < b.1 := l
  by_cases k : a + D.N ≤ n ↔ b + D.N ≤ n
  · simp only [twistedWeights₂, k, add_lt_add_iff_right, e]; exact mul_lt_mul_of_pos_left (by split_ifs <;> omega) κ
  have bd (i : Fin D.N) : -D.h 0 ≤ D.h i ∧ D.h i ≤ D.h 0 := by
    change -(D.κ * (D.b - (0 : ℕ)) : ℤ) ≤ D.κ * (D.b - i.1) ∧ (D.κ * (D.b - i.1) : ℤ) ≤ D.κ * (D.b - (0 : ℕ))
    rw [← mul_neg]; constructor <;> exact mul_le_mul_of_nonneg_left (by omega) κ.le
  have := bd (Fin.ofNat _ a)
  have := bd (Fin.ofNat _ b)
  simp only [twistedWeights₂]; split_ifs <;> omega

variable (P) in
include P in
theorem mem_of_norm {a : N.Λ} (h : ‖a.1‖ < 1) : a ∈ maximalIdeal N.Λ := fun u => by
  obtain ⟨M, le⟩ := P.point.bdd
  obtain ⟨v, e⟩ := u.exists_right_inv
  obtain ⟨n, lt⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).mul_const M).eventually_lt_const ((zero_mul M).trans_lt one_pos)).exists
  grw [← le (algebraMap N.Λ _ (v ^ n)), P.ι_eq, Subalgebra.coe_pow, ← norm_pow, ← norm_mul, ← mul_pow, ← Subalgebra.coe_mul, e] at lt
  simp at lt

theorem good {ζ : OrdinaryEigenvalueData 𝔜} {σ : Site ζ.toKind u} {j} {M : L.Loc.Model 𝔈 σ.v.K} {c : Test σ P i b} {z : PlainUniversalRingEmpty O D n →ₐ[O] N.Λ}
    (Z : Centre ζ M c j z) (ok : Ok C ζ.toKind) (anti : StrictAnti (twistedWeights₂ D n j)) : ∀ᶠ a in σ.aims S N, ∀ τ : Line ζ.toKind S, a.MatchesLineData τ →
    (((uP O D Empty n).map z).mat (frob τ.q.1)).charpoly.rootMultiplicity a.α = 1 →
    ∃ I ∈ σ.generic, ∀ (R) (x : Tay N.E _ R) (η θ), x.pt = z → Z.Model η θ → a.Good 𝔈 τ c I x η (θ τ.T') := by
  let _ := Z.alg
  have pt : An.IsPt p P.ι := ⟨P.point, fun a => (P.ι_eq (Z.alg.algebraMap a)).trans ((Z.z2 a).trans (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C _))⟩
  have hφ := (An.ContinuationRules.cen_ref_of_strictAnti (R := N.Λ) (F := M) anti).cont
  have wild (T : D.K.Lev) : wildLev D.K ≤ T := T.isLevel.2
  simp only [Site.aims, eventually_bind, eventually_iSup, eventually_map, eventually_inf_principal]
  filter_upwards [Z.low, RetractionPrimitivity.eventually_exists_tame_isPrimitive_xi D.B ζ.t ζ.j (wild (ζ.X ⊔ S)) fun w m => ok.fixed w (wild _ m)] with T low ⟨_, γ, _, pr⟩
  filter_upwards [low] with ⟨r, _⟩ low lam tame
  rw [← Z.ω_eq] at low
  have ord := An.MeasureTaylorSeries.ord_tay (F := M) (ω := Z.ω) (n := c.first.toNat + 1) pt c.rigid c.γ hφ (push _ (r.φ.prod lam) (Z.Θ T))
    (by rw [Iwasawa.push_push]; exact An.MeasureTaylorSeries.ord_of_le pt c.rigid hφ low)
  have lim : Tendsto (fun z : C => if ζ.dual then z else z⁻¹) (𝓝 1) (𝓝 1) := by cases ζ.dual; exacts [by simpa using tendsto_inv₀ (one_ne_zero' C), tendsto_id]
  have near := eventually_norm_sub_lt (1 : C) one_pos
  filter_upwards [(near.and (lim.eventually (near.and ord))).comap fun x : D.K.G × N.Λ => x.2.1]
  clear ord
  rintro ⟨g, α⟩ ⟨hα, hz, ord⟩ ⟨-, one, lg⟩ τ on mult
  dsimp only at hα hz ord one lg mult on ⊢
  replace hα := mem_of_norm P (a := α - 1) hα
  obtain ⟨β, rt, rt'⟩ : ∃ β : N.Λ, β.1 = (if ζ.dual then α.1 else α.1⁻¹) ∧ if ζ.dual then β = α else β * α = 1 := by
    obtain ⟨β, e⟩ := (isUnit_of_mem_nonunits_one_sub_self α ((mem_maximalIdeal _).1 (sub_mem_comm_iff.1 hα))).exists_left_inv
    split_ifs; exacts [⟨α, rfl, rfl⟩, ⟨β, eq_inv_of_mul_eq_one_left (congrArg Subtype.val e), e⟩]
  rw [← rt] at hz ord
  have hβ := mem_of_norm P (a := β - 1) hz
  have cl : T.toCl (frob τ.q.1) = T.toCl g := on.cl
  obtain rfl : τ.T = T := on.T
  obtain ⟨Q, fac, ne⟩ := factor_rev Z.ρ Z.ρ_eq mult rt'
  have eul := tay_euler (small_𝕆 hβ) fac rfl (r.φ.prod lam) (by rw [cl]; exact Prod.ext one lg) Z.Θ (Z.norm _ _ _ τ.le τ.le')
  have at₀ := An.MeasureTaylorSeries.isAt_more r.isAt tame
  have hπ (g) : (r.φ.prod lam).comp (RetractionPrimitivity.low τ.le'.le) (τ.T'.toCl g) = _ := congrArg (r.φ.prod lam) (RetractionPrimitivity.low_toCl τ.le'.le g)
  generalize (r.φ.prod lam).comp (RetractionPrimitivity.low τ.le'.le) = π at hπ eul
  have at₁ : (more σ.𝒯.an).IsGlobalTwistAt τ.T' π := by
    have (g : 𝔾 p) : π (ArtinSoluble.cl D.K.G τ.T'.set g) = r.φ.prod lam (ArtinSoluble.cl D.K.G τ.T.set g) := by
      unfold ArtinSoluble.cl; split_ifs; exacts [hπ _, (map_one π).trans (map_one (r.φ.prod lam)).symm]
    exact ⟨fun w => (this _).trans (at₀.here w), fun v n g m => (this _).trans (at₀.away v n g m)⟩
  have gen : ∀ᶠ χ in σ.generic, _ := (GenericTwists.generic_small (p := p)).and (GenericTwists.evAt_generic (O := O) ((tay p σ.𝒯.G (small_𝕆 hβ) (push _ π (Z.Θ τ.T'))).coeff 1))
  refine ⟨_, gen, ?_⟩
  rintro R x η θ rfl ⟨Λ, z2, out, e, nil, s, Θ, eq, η', hη, φ, cont, ω, ext⟩
  obtain ⟨X, ρ, fin, sca, hρ, quo⟩ := exists_pt c ok (fun a => ⟨_, z2 a, Z.z2 a⟩) out e nil M cont ω
  obtain ⟨_, _, y, _, yf, ye⟩ := exists_tay (E := N.E) out e nil
  replace yf : ⇑y.f = out := yf
  have deep : (ζ.X ⊔ S).DeepLE τ.T' := τ.le.trans τ.le'
  obtain ⟨f₀, -, -, c₀⟩ := ext _ τ.le (more σ.𝒯.an) _ (.fst _ _) at₀ σ.𝒯.π₀ X fin sca
  obtain ⟨f₁, a₁, b₁, c₁⟩ := ext _ deep (more σ.𝒯.an) _ (.fst _ _) at₁ σ.𝒯.π₀ X fin sca
  obtain ⟨f₂, a₂, b₂, -⟩ := ext _ deep (more (more σ.𝒯.an)) _ ((ContinuousMonoidHom.fst σ.𝒯.G 𝐙).comp (.fst _ 𝐙)) (An.MeasureTaylorSeries.isAt_more at₁ τ.tame') σ.𝒯.π₀ X fin sca
  have e₁ : η'.comp (ContinuousMonoidHom.fst σ.𝒯.G 𝐙).toMonoidHom = η'.comp (.fst _ 𝐙) := MonoidHom.ext fun _ => rfl
  have e₂ : η'.comp ((ContinuousMonoidHom.fst σ.𝒯.G 𝐙).comp (.fst _ 𝐙)).toMonoidHom = (η'.comp (.fst _ 𝐙)).comp (.fst _ 𝐙) := MonoidHom.ext fun _ => rfl
  rw [e₁] at a₁; rw [e₂] at a₂
  replace c₀ := c₀ ⟨C, P.ι, pt⟩ ρ hρ
  replace c₁ := An.MeasureTaylorSeries.continues_tay hβ hφ (c₁ ⟨C, P.ι, pt⟩ ρ hρ) hz (P.ι_eq β) 1
  rw [← Nat.cast_smul_eq_nsmul N.Λ] at c₀ c₁
  rw [An.MeasureTaylorSeries.coeff_smul, eul, smul_smul] at c₁
  have nz {a : N.Λ} (h : a ≠ 0) : P.ι (algebraMap _ _ a) ≠ 0 := fun k => h (Subtype.ext ((P.ι_eq a).symm.trans k))
  have p0 : ((p ^ s : ℕ) : N.Λ) ≠ 0 := NeZero.ne _
  replace ord := ord ⟨_, _, nz p0, c₀⟩ β hβ (P.ι_eq β) _ _ (nz (mul_ne_zero p0 ne)) c₁
  have hβ' : algebraMap N.E.Λ Λ β - 1 ∈ maximalIdeal Λ := by simpa only [map_sub, map_one] using map_nonunit (algebraMap N.E.Λ Λ) _ hβ
  have h₁ : (1 : Λ) - 1 ∈ maximalIdeal Λ := by simp
  have sm (g) : (η' g).1 - 1 ∈ maximalIdeal Λ := fun u => (u.map e).ne_zero (by rw [map_sub, (hη g).2, map_one, sub_self])
  obtain ⟨q, hq⟩ := (NeZero.ne ((p ^ s : ℕ) : N.E.κ)).isUnit.map (algebraMap _ R)
  rw [show θ τ.T' = q⁻¹.1 • y.f ∘ meas (Θ τ.T') by
    rw [yf, (eq _ deep).1 (prim τ rfl lam (cl ▸ lg) pr), ← Nat.cast_smul_eq_nsmul R, ← hq.trans (map_natCast ..), smul_smul, q.inv_mul, one_smul]]
  refine good_of c ok y on one (simple x τ.q hα mult) hπ (small_𝕆 hβ') (small_𝕆 h₁) (by rw [yf, out.commutes]; exact (R.r.commutes β.1).trans rt) sm
    (by rw [← show _ = ⇑η from funext fun g => (hη g).1]; exact cont_out (p := p) out sm) (by rw [yf, ye]; exact hη) _ q⁻¹.isUnit gen (fun χ h => ⟨h.1, ?_⟩) fun Θ' m k => ?_
  · refine int_unit y e (algebraMap N.E.Λ Λ) (by rw [yf]; exact out.commutes) nil h.1 fun k => ord ?_
    have sec : e (algebraMap N.E.Λ Λ β) = β := FaithfulSMul.algebraMap_injective N.E.Λ N.E.κ (by rw [← ye, ← y.res, yf, out.commutes]; exact R.r.commutes β.1)
    have nat := congrArg (PowerSeries.coeff 1) (An.MeasureTaylorSeries.tay_map (p := p) (small_𝕆 hβ') (MC.𝕆.map e) (small_𝕆 hβ) (by rw [An.ContinuationRules.map_alg, sec]) (push _ π (Θ τ.T')))
    rw [← Iwasawa.push_mapCoeff, show Iwasawa.mapCoeff _ (MC.𝕆.map e) (Θ τ.T') = _ from (eq _ deep).2, PowerSeries.coeff_map] at nat
    replace k := (congrArg (MC.evAt ((Units.map (algebraMap O N.Λ).toMonoidHom).comp χ)) nat).trans k
    simp only [map_nsmul] at k
    rw [nsmul_eq_mul] at k
    replace k := h.2 ((mul_eq_zero.1 k).resolve_left fun k => nz p0 (by rw [map_natCast, k, map_zero]))
    have := An.MeasureTaylorSeries.jet_scale pt c.rigid c.γ c₁ c₁ 1 0 (by rw [mul_smul, ← eul, k]; simp only [smul_zero])
    simp only [map_one, map_zero, one_mul, zero_mul] at this
    exact ⟨0, this.trans (mul_zero _).symm⟩
  have van : An.MeasureTaylorSeries.Van ζ.t b ω M φ (more σ.𝒯.an) X c.first (c.γ.χ.comp σ.𝒯.S.π) (MC.tw (η'.comp (.fst _ 𝐙)) Θ') := by
    obtain rfl | rfl := m
    · exact ⟨f₁, a₁, b₁⟩
    rw [← tay_tw (η := η'.comp (.fst _ 𝐙)) _ (sm ·.1)]
    exact An.MeasureTaylorSeries.Van.coeff (𝒯 := more σ.𝒯.an) ⟨f₂, a₂, b₂⟩ cont h₁ (z := 1) (by simp) (by simp) 1
  obtain ⟨f, a, b⟩ := van.coeff cont hβ' hz (sca β) k
  have loc := congrArg c.γ.χ.comp σ.𝒯.π₀
  simp only [← tay_tw _ sm, yf]
  exact quo _ _ _ _ a (An.MeasureTaylorSeries.continues_tay hβ' cont a₁ hz (sca β) 1) (fun q => ⟨b q _ loc, An.MeasureTaylorSeries.coef_zero (𝒯 := σ.𝒯.an) (b₁ q) _ 1 _ loc⟩)
    (by rw [An.MeasureTaylorSeries.jet_map c.rigid c.γ a₁ hβ' hz (sca β)]; exact ord)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio
