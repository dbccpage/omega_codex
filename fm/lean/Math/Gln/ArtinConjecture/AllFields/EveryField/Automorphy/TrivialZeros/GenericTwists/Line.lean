import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GenericTwists.Vanishing
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Diagonal
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GenericTwists
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ}
  {a : CommonLineData N σ} {τ : Line k S}

theorem isGood_zero (c : Test σ P i b) : c.IsGood 𝔈 0 1 := by
  have : Fact (7 ≤ p) := ⟨D.B.seven_le⟩
  let := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have hol (x : C) := Companions₂.Torus.holOn_const (𝒯 := σ.𝒯) (t := k.t) (C := C) (m := c.m) x
  have : (σ.𝒯.far 𝔈 k.t C c.m).NeBot := ⟨fun e => zero_ne_one (Companions₂.Torus.eqOn_of_far (𝔈 := 𝔈) (hol 0) (hol 1) (by rw [e]; trivial) c.γ.mem_hyp)⟩
  have near := Companions₂.Torus.far_near (𝒯 := σ.𝒯) (𝔈 := 𝔈) (t := k.t) (C := C) (m := c.m)
  refine ⟨one_ne_zero, 0, 1, _, _, zero_mem (L.Bdry.dagger _ _), one_mem (L.Bdry.dagger _ _), one_ne_zero, mul_comm _ _, hol 0, hol 1, by simp [c.γ.jet_const],
    by simp [c.γ.jet_const], .inr one_ne_zero, ((near.eventually (σ.𝒯.E.val_one P.point)).mono fun _ => ne_zero_of_eq_one).frequently,
    (near.eventually (σ.𝒯.E.val_zero P.point)).mono fun _ h => ?_⟩
  rw [zero_mul, one_mul]; exact h.symm

theorem mem_congr {c : Test σ P i b} {F F'} (h : F ∈ c.𝓡 𝔈) (e : ∀ᶠ χ in σ.generic, F χ = F' χ) : F' ∈ c.𝓡 𝔈 := by
  have key {κ W I : Type} [Field κ] [AddCommGroup W] [Module κ W] {M : Submodule κ (I → W)} {l : Filter I} {F F'} (h : F ∈ M) (e : ∀ᶠ χ in l, F χ = F' χ)
      (z : ∀ F : I → W, (∀ᶠ χ in l, F χ = 0) → F ∈ M) : F' ∈ M := (M.sub_mem_iff_right h).1 (z _ (e.mono fun _ => sub_eq_zero.2))
  obtain ⟨⟨⟨m⟩, -⟩⟩ := An.Two.nonempty N.Λ σ.𝒯.ℓ_eq
  refine key (W := N.E.W) h e fun F z => Submodule.subset_span ⟨m, 0, 1, by rw [m.edge.map_zero, m.edge.map_one]; exact isGood_zero c, z.mono fun χ z => z.trans ?_⟩
  beta_reduce
  rw [m.mc.map_zero, RingHom.map_zero, RingHom.map_zero, zero_mul, TensorProduct.tmul_zero]

theorem tw_toCl {M : Type} [Monoid M] {T} (l : a.T ≤ T) (χ : σ.𝒯.G →* M) (g) : a.tw T χ (T.toCl g) = χ (a.r.φ (a.T.toCl g)) :=
  congrArg χ (T.desc_toCl (.mono (S := a.T) (fun g m => (congrArg a.r.φ (show a.T.toCl g = 1 from (QuotientGroup.eq_one_iff g).2 m)).trans (map_one _)) l) g)

theorem twist_eq {E : Scal O} {R : ArtinLocalAlgebra E.κ} (on : a.MatchesLineData τ) (one : a.r.φ (a.T.toCl a.g) = 1) {Q : Polynomial R} {α} (s : Simple Q α) :
    IsCont E.Λ (τ.twist 1 Q α) ∧ ∀ χ : σ.𝒯.G →* Oˣ, Line.IsSmall χ → ∀ g, τ.twist (a.tw τ.T χ) Q α g = τ.twist 1 Q α g * algebraMap O R (a.tw τ.T' χ g) := by
  obtain ⟨c, ker, rt⟩ := (τ.twist_eq_iff (χ := 1) (fun _ => by simp) s _).1 rfl
  generalize τ.twist 1 Q α = ψ at *
  have l := on.T.ge.trans τ.le'.le
  refine ⟨c, fun χ sm => ?_⟩
  obtain ⟨ψ', e⟩ : ∃ ψ' : τ.T'.LevelClassGroup →* R, ⇑ψ' = fun g => ψ g * algebraMap O R (a.tw τ.T' χ g) :=
    ⟨ψ * (algebraMap O R).toMonoidHom.comp ((Units.coeHom O).comp (a.tw τ.T' χ)), rfl⟩
  rw [(τ.twist_eq_iff (χ := a.tw τ.T χ) (fun _ => sm _) s ψ').2]; exact congrFun e
  have : a.r.φ (a.T.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) = 1 := by split_ifs <;> simp only [map_inv, on.cl, one, inv_one]
  simp only [e, tw_toCl l, tw_toCl on.T.ge, this, map_one, Units.val_one, mul_one]
  exact ⟨c.mul (isCont_twist (χ := a.tw τ.T' χ) fun _ => sm _), fun g h => by rw [ker g h, MonoidHom.one_apply, Units.val_one, map_one, one_mul], rt⟩

theorem exists_der {E : Scal O} {R : ArtinLocalAlgebra E.κ} (on : a.MatchesLineData τ) (one : a.r.φ (a.T.toCl a.g) = 1) {Q : Polynomial R} {α} (s : Simple Q α) {θ} (m : IsMeas θ)
    (ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) : ∃ ν : Meas R σ.𝒯.G, IsMeas ν ∧ ∀ χ : σ.𝒯.G →* Oˣ, Line.IsSmall χ →
    integ ν (fun g => algebraMap O R (χ g)) = τ.der (a.tw τ.T χ) θ Q α ξ ∧ ∀ η : σ.𝒯.G →* R, IsCont E.Λ η →
    integ ν (fun g => algebraMap O R (χ g) * η g) = integ θ fun g => padicIntHom p O (ξ g).toAdd • (τ.twist (a.tw τ.T χ) Q α g * a.tw τ.T' η g) := by
  obtain ⟨c, e⟩ := twist_eq on one s
  obtain ⟨ν, m, h⟩ := meas_push m (((IsCont.padic (IsScal.p_mem (p := p)) (padicIntHom p O) (continuous_toAdd.comp (map_continuous ξ))).localHom (algebraMap O E.Λ)).smul c)
    (IsFiniteZpModule.continuous (a.tw τ.T' (.id _)))
  refine ⟨ν, m, fun χ sm => ⟨(h _ (isCont_twist sm)).trans ?_, fun η c => (h _ ((isCont_twist sm).mul c)).trans ?_⟩⟩ <;>
  · refine congrArg (integ θ) (funext fun g => ?_)
    simp only [e χ sm, algebraMap_smul, smul_mul_assoc, mul_assoc]; rfl

theorem ratio_one (θ : Meas R τ.T'.LevelClassGroup) (Q χ) : a.ratio τ 1 θ Q χ = τ.ratio (a.tw τ.T χ) θ Q a.α := by
  simp only [CommonLineData.ratio, show a.tw τ.T' (1 : σ.𝒯.G →* R) = 1 from rfl, MonoidHom.one_apply, mul_one]; rfl

theorem ratio_eq (on : a.MatchesLineData τ) (one : a.r.φ (a.T.toCl a.g) = 1) {Q : Polynomial R} (s : Simple (E := N.E) Q a.α) {θ θ' : Meas R τ.T'.LevelClassGroup} (m : IsMeas θ)
    (m' : IsMeas θ') {η : σ.𝒯.G →* R} (c : IsCont N.E.Λ η) (r : ∀ g, R.r (η g) = 1) : ∀ᶠ χ in σ.generic, IsUnit (τ.der (a.tw τ.T χ) θ Q a.α τ.lam) →
    τ.ratio (a.tw τ.T χ) θ Q a.α = τ.ratio (a.tw τ.T χ) θ' Q a.α → a.ratio τ η θ Q χ = a.ratio τ η θ' Q χ := by
  choose ν m e f using exists_der on one s m
  choose ν' m' e' f' using exists_der on one s m'
  refine (ratio_spread (m τ.ξ) (m τ.lam) (m' τ.ξ) (m' τ.lam) c r).mp (generic_small.mono fun χ sm h => ?_)
  beta_reduce at h
  rw [e _ χ sm, e _ χ sm, e' _ χ sm, e' _ χ sm, f _ χ sm η c, f _ χ sm η c, f' _ χ sm η c, f' _ χ sm η c] at h
  exact h

theorem isMeas_Xi {E : Scal O} {R : ArtinLocalAlgebra E.κ} {T} {x : D.K.G → Mat n R} {B : Type} [CommRing B] [CA.IsCNL B] [PComplete p B] [Algebra E.Λ B] [fin : Module.Finite E.Λ B]
    (i : B →ₐ[E.Λ] R) {y : MatRep D.K.G (Fin (n + 1)) B} (s : MC.Small T y) (e : ∀ g, (y g).map i = k.rep x g) : IsMeas (k.KuriharaMeasure T x) := by
  have key {P : Meas R T.LevelClassGroup → Prop} (h : ∃ v, P v) (u : ∀ w, P w → IsMeas w) : IsMeas (Classical.epsilon P) := u _ (Classical.epsilon_spec h)
  refine key ⟨_, B, _, inferInstance, inferInstance, _, i, y, fin, s, e, rfl⟩ ?_
  rintro _ ⟨B, _, _, _, _, i, y, _, -, -, rfl⟩
  exact isMeas_of_finite i.toLinearMap _

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GenericTwists
