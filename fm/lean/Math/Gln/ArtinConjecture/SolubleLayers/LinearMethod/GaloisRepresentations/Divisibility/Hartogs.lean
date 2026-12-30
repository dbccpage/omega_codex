import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerCone
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Hartogs.DepthOnePrimes
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}

namespace HartogsAlgebra
variable {A κ : Type} [CommRing A] [CA.IsCNL A] [Algebra A R] [IsLocalRing R] [Fintype κ] [DecidableEq κ] {θ : Sys D Λ}
  {ρ : Det D.GK (ZMod p) Λ} {γ : D.GK} {x : 𝔸 D.B Λ S →+* R} {r W : MatRep D.GK (ZMod p) R} {l : ZMod p → R} {Q : ι → Marked p}
  {e : Fin (2 * half D.K (ZMod p)) → Chain D.K R (ZMod p)} {v v' : (Fin (half D.K (ZMod p)) ↪o Fin (2 * half D.K (ZMod p))) → R}

variable (A θ x W l e v Q) in
def Serves : Prop := ∀ M : LModel (K := D.K) A W S.S Q, ∃ u : Rˣ, θ.IsKurihara₂ x Q (u • M.delta (fun _ => l) e v)

theorem coset_comp (c : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) (f : κ ↪ ι) : InCoset (K := D.K) S.S (Q ∘ f) (ramificationClassKer S) γ :=
  ⟨c.toIsNew.comp f, fun _ => c.le _, fun _ => c.frob _⟩

theorem coset_sum (c : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) {P : κ → Marked p} (d : InCoset (K := D.K) S.S P (ramificationClassKer S) γ)
    (n : ∀ i, (P i).w ∉ primes D.K Q) : InCoset (K := D.K) S.S (Sum.elim Q P) (ramificationClassKer S) γ := by
  refine ⟨⟨Sum.rec c.deep d.deep, Sum.rec c.not_mem d.not_mem, ?_⟩, Sum.rec c.le d.le, Sum.rec c.frob d.frob⟩
  rintro (i | i) (j | j) g m e
  exacts [congrArg _ (c.inj i j g m e), (n j (Set.mem_iUnion.2 ⟨i, g, m, e⟩)).elim,
    (n i (Set.mem_iUnion.2 ⟨j, g⁻¹, inv_mem m, inv_smul_eq_iff.2 e.symm⟩)).elim, congrArg _ (d.inj i j g m e)]

namespace At
variable (h : At A ρ γ θ.b x r W l)
include h

theorem delta_map (M : LModel (K := D.K) A W S.S Q) {A' R' : Type} [CommRing A'] [CA.IsCNL A'] [CommRing R'] [Algebra A' R'] (j : A →+* A')
    [IsLocalHom j] (f : R →+* R') (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) : ∃ M' : LModel (K := D.K) A' (W.map f) S.S Q,
    ∀ e v, M'.delta (fun _ => f ∘ l) (Chain.map f ∘ e) (f ∘ v) = f ∘ M.delta (fun _ => l) e v := by
  obtain ⟨M', k⟩ := GModel.exists_map (S.level.union (isPrimeSet_primes _ Q)) (S.level.1.diff (isLevel_pPlaces _).stable).stable
    (fun _ m => .inl m.1) (h.repW.mono Set.subset_union_left) M j f hf
  refine ⟨M', fun e v => funext fun J => ?_⟩
  simp only [GModel.delta, Fintype.linearCombination_apply, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    GModel.num, ← k]
  exact Finset.sum_congr rfl fun I _ => congrArg (_ * M'.det ·) (funext (Sum.rec (fun _ => rfl) fun i => by simp [Chain.map]))

variable (hρ : IsDet ρ θ.H) (hγ : Fix.IsPivot D.B D.toR ρ γ)
include hρ hγ

section
variable (c : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ)
include c

theorem areLines : θ.AreLines x Q r fun _ => l :=
  c.areLines h.good h.through h.branch hγ.good hγ.ell (fun i => c.H_eq h.good hρ hγ i ▸ hγ.root) h.rep h.line

theorem passes : θ.Through x Q := (h.areLines hρ hγ c).toThrough h.good

theorem isLineMat_frobenius (i) : IsLineMat 1 (W (inK D.K (Q i).φ)) l 0 0 := by
  have a := h.areLines hρ hγ c
  rw [h.apply, a.through, ← map_branch (x.comp (algebraMap Λ _)), a.branch]
  simpa using a.line i

theorem model : Nonempty (LModel (K := D.K) A W S.S Q) := nonempty_lModel h.tame c.toIsNew h.repW (h.isLineMat_frobenius hρ hγ c)

variable (he : Indep A W e)
include he

theorem serves_of (f : κ ↪ ι) (M : LModel (K := D.K) A W S.S Q) (u : Rˣ) (k : θ.IsKurihara₂ x Q (u • M.delta (fun _ => l) e v)) :
    Serves A θ x W l (Q ∘ f) e v := fun M' => by
  obtain ⟨t, ht⟩ := GModel.num_comp h.tame c.toIsNew h.repW (h.isLineMat_frobenius hρ hγ c) f M M'
  obtain ⟨d, hd⟩ := (h.passes hρ hγ (coset_comp c f)).exists_isKur
  obtain ⟨s, hs⟩ := h.simple.neg.pow (Finset.univ.map f)ᶜ.card
  refine ⟨s⁻¹ * (u * t), (congrArg _ ?_).mp hd⟩
  rw [mul_smul, eq_inv_smul_iff]
  ext J
  have := (h.passes hρ hγ c).shrink f k hd J
  simp only [c.H_eq h.good hρ hγ, Finset.prod_const, map_neg, ← hs] at this
  refine this.symm.trans ?_
  obtain ⟨w, cy, -⟩ := he
  simp only [GModel.delta, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul, Finset.mul_sum, Units.val_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [ht (e ∘ I) fun _ => Submodule.subset_span ⟨_, cy _⟩, mul_left_comm (v I), ← mul_assoc]; rfl

theorem shrink (s : Serves A θ x W l Q e v) (f : κ ↪ ι) : Serves A θ x W l (Q ∘ f) e v :=
  let ⟨M⟩ := h.model hρ hγ c; (s M).elim (h.serves_of hρ hγ c he f M)

theorem solve (tie : θ.KuriharaIdentity ρ) (a : Ample x) (M : LModel (K := D.K) A W S.S Q) {d} (hd : θ.IsKurihara₂ x Q d) :
    ∃ v, M.delta (fun _ => l) e v = d ∧ (IsField R → IsPure v) := by
  obtain ⟨d', k, sp, fo⟩ := tie γ hγ S A R x r l h.map_eq (h.sound a) ι Q _ (h.areLines hρ hγ c)
  obtain rfl := (h.passes hρ hγ c).unique hd k
  obtain ⟨e1, e2⟩ := he.forms_eq h.tame h.repW h.hasNoResidualInvariants_of_representedAt c.toIsNew (h.isLineMat_frobenius hρ hγ c) M
  rw [← h.tw_eq] at sp fo
  by_cases f : IsField R
  · obtain ⟨_, ⟨a, rfl⟩, k⟩ := e1.le (fo (.inl f))
    exact ⟨_, k, fun _ => isPure_pluckerVector a⟩
  · exact (e2.le sp).imp fun _ k => ⟨k, (absurd · f)⟩
end

theorem exists_serves [IsDomain R] [IsNoetherianRing R] (he : Indep A W e) (tie : θ.KuriharaIdentity ρ)
    (am : ∀ (R' : Type) [CommRing R'] [IsLocalRing R'] (f : R →+* R'), Shallow ((maximalIdeal R').comap f) → Ample (f.comp x)) :
    ∃ v, IsPure v ∧ ∀ (n : ℕ) (Q : Fin n → Marked p), InCoset (K := D.K) S.S Q (ramificationClassKer S) γ → Serves A θ x W l Q e v := by
  obtain ⟨k, _, _, _, _, hk⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra R k) (_ : IsFractionRing R k) (_ : Algebra A k),
    ∀ a, algebraMap R k (algebraMap A R a) = algebraMap A k a := ⟨FractionRing R, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => rfl⟩
  have inj := IsFractionRing.injective R k
  have h' := h.map (.id A) _ hk
  have he' := he.map (.id A) _ hk
  have ak := am k (algebraMap R k) fun a m _ _ _ => by simpa using m
  obtain ⟨w, hw, τ, hτ, un⟩ := (h'.sound ak).ram
  have ad := ((h'.sound ak).adapted hγ.eps hw hτ fun o => (un _ o.orderOf_pos).ne_zero (by
    rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self])).1
  rw [← h'.tw_eq] at ad
  have key {ι : Type} [Fintype ι] [DecidableEq ι] {Q : ι → Marked p} (c : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ)
      (sep : Separates (K := D.K) A (W.map (algebraMap R k)) S.S Q fun _ => algebraMap R k ∘ l) :
      ∃ v, IsPure v ∧ Serves A θ x W l Q e v ∧ ∀ v', Serves A θ x W l Q e v' → ∃ u : Rˣ, v' = u • v := by
    obtain ⟨M⟩ := h.model hρ hγ c
    obtain ⟨d, hd⟩ := (h.passes hρ hγ c).exists_isKur
    obtain ⟨M', hM⟩ := h.delta_map M (.id A) _ hk
    replace sep := (ad.toRegular.separates_iff c.toIsNew (h'.isLineMat_frobenius hρ hγ c) M' he').1 sep
    obtain ⟨z, hz, pure⟩ := h'.solve hρ hγ c he' tie ak M' (hd.map _)
    have this (I) : ∃ t, algebraMap R k t = z I := hartogs _ fun 𝔮 _ sh => by
      let f := algebraMap R (Localization.AtPrime 𝔮)
      obtain ⟨N, hN⟩ := h.delta_map M (.id A) f fun _ => rfl
      obtain ⟨y, hy, -⟩ := (h.map (.id A) f fun _ => rfl).solve hρ hγ c (he.map (.id A) f fun _ => rfl) tie
        (am _ f ((congrArg Shallow (Localization.AtPrime.under_maximalIdeal (I := 𝔮))).mpr sh)) N (hd.map _)
      obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite 𝔮.primeCompl y
      choose t ht using hs
      have : f ∘ M.delta (fun _ => l) e t = f ∘ (s.1 • d) := by
        rw [← hN, show f ∘ t = s.1 • y from funext ht, LinearMap.map_smul_of_tower, hy]; ext; simp [f, Algebra.smul_def]
      refine ⟨s, s.2, t I, congrFun (sep (a₁ := algebraMap R k ∘ t) (a₂ := s.1 • z) ?_) I⟩
      rw [hM, (IsLocalization.injective _ 𝔮.primeCompl_le_nonZeroDivisors).comp_left this, LinearMap.map_smul_of_tower, hz]
      ext; simp [Algebra.smul_def]
    choose v hv using this
    obtain rfl : algebraMap R k ∘ v = z := funext hv
    obtain rfl := inj.comp_left ((hM e v).symm.trans hz)
    refine ⟨v, (pure (Field.toIsField k)).of_map inj, h.serves_of hρ hγ c he (.refl _) M 1 (by rwa [one_smul]), fun v' s => ?_⟩
    obtain ⟨u, hu⟩ := s M
    refine ⟨u⁻¹, eq_inv_smul_iff.2 (inj.comp_left (sep ((hM _ _).trans (.trans (congrArg _ ?_) (hM _ _).symm))))⟩
    exact (map_smul _ u.1 _).trans ((h.passes hρ hγ c).unique hu hd)
  obtain ⟨_, Q₀, c₀, -, s₀⟩ := ad.exists_separates S.level.1
  obtain ⟨v, pure, -, un₀⟩ := key c₀ s₀
  refine ⟨v, pure, fun n Q c => ?_⟩
  obtain ⟨_, Q₁, c₁, new, s₁⟩ := ad.exists_separates ((isPrimeSet_primes _ Q₀).union (isPrimeSet_primes _ Q))
  obtain ⟨v₁, -, -, un₁⟩ := key c₁ s₁
  have sm {n} {Q : Fin n → Marked p} {u : Rˣ} {v} (s : Serves A θ x W l Q e (u • v)) : Serves A θ x W l Q e v := fun M =>
    let ⟨t, k⟩ := s M; ⟨t * u, by rwa [mul_smul, u.smul_def, ← map_smul]⟩
  have far {n} {Q : Fin n → Marked p} (c : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) (new : ∀ i, (Q₁ i).w ∉ primes D.K Q) : Serves A θ x W l Q e v₁ := by
    have c' := coset_sum c c₁ new
    obtain ⟨v', -, s, -⟩ := key c' (ad.toRegular.separates_of_comp c'.toIsNew (h'.isLineMat_frobenius hρ hγ c') .inr s₁)
    obtain ⟨u, rfl⟩ := un₁ v' (h.shrink hρ hγ c' he s .inr)
    exact sm (h.shrink hρ hγ c' he s .inl)
  obtain ⟨u, rfl⟩ := un₀ _ (far c₀ fun i m => new i (.inl m))
  exact sm (far c fun i m => new i (.inr m))

end HartogsAlgebra.At

theorem Sys.KuriharaIdentity.exists_vector [IsDomain Λ] {θ : Sys D Λ} {ρ} (h : θ.KuriharaIdentity ρ) (hρ : IsDet ρ θ.H) {γ} (hγ : Fix.IsPivot D.B D.toR ρ γ)
    (hb : D.branch Λ θ.b γ = 1) (hS : Roomy S γ) {A : Type} [CommRing A] [CA.IsCNL A] [IsLocalRing R] [Algebra A R]
    {x : 𝔸 D.B Λ S →+* R} (hx : chi x γ = 1) (j : Iwasawa Λ (Torus D.K.toSubgroup S.S) →+* A) [IsLocalHom j]
    (hj : ∀ a, x (algebraMap _ _ a) = algebraMap A R (j a))
    (irr : ρ.IrreducibleAt ⊤ ((maximalIdeal R).comap (x.comp (algebraMap Λ _))))
    (simple : IsUnit (x (algebraMap Λ _ ((ρ.poly γ).derivative.eval 1)))) :
    ∃ (r : MatRep D.GK (ZMod p) R) (l e v : _), ρ.map (x.comp (algebraMap Λ _)) = .of r ∧ r.IsRep A D.pR ∧
      IsLineMat 1 (r γ) l 0 0 ∧ (tw x θ.b r).IsRep A S.S ∧ HasNoResidualInvariantsAboveP (K := D.K) A (tw x θ.b r) ∧
      Indep (K := D.K) A (tw x θ.b r) e ∧ IsPure v ∧
      ∀ (n : ℕ) (Q : Fin n → Marked p), InCoset (K := D.K) S.S Q (ramificationClassKer S) γ → ∀ M : LModel (K := D.K) A (tw x θ.b r) S.S Q,
        ∃ u : Rˣ, θ.IsKurihara₂ x Q (u • M.delta (fun _ => l) e v) := by
  obtain ⟨C, _, _, _, _, y, f, _, rfl, hy, am⟩ := HartogsAlgebra.exists_stalk hS hx
  obtain ⟨_, ey⟩ : ∃ _ : Algebra (Iwasawa Λ (Torus D.K.toSubgroup S.S)) C, ∀ a : Iwasawa Λ (Torus D.K.toSubgroup S.S),
    y (algebraMap _ _ a) = algebraMap _ C a := ⟨(y.comp (algebraMap _ _)).toAlgebra, fun _ => rfl⟩
  have : CA.IsCNL (Iwasawa Λ (Torus D.K.toSubgroup S.S)) := {}
  rw [RingHom.comp_assoc, ← Ideal.comap_comap, maximalIdeal_comap] at irr
  replace simple := IsUnit.of_map f _ simple
  obtain ⟨r, l, er, rep, line, hW⟩ := hρ.exists_rep hS.good (.id _) ey irr hγ.root simple
  have a : HartogsAlgebra.At _ ρ γ θ.b y r _ l := ⟨hS.good, ⟨D.p_ne_two, D.K_complex, S.level, hS.two.imp fun _ m => ⟨m.1.1, fun k => m.1.2 (.inl k)⟩⟩,
    ⟨.id _, inferInstance, ey⟩, er, fun 𝔪 m => by rwa [eq_maximalIdeal m, ← er, Det.irreducibleAt_map], rep, rfl, (hW _).1, hy, hb, simple, line⟩
  obtain ⟨e, he⟩ := exists_indep a.tame a.repW a.hasNoResidualInvariants_of_representedAt
  obtain ⟨v, pure, s⟩ := a.exists_serves hρ hγ he h am
  have hf (a) := (congrArg f (ey a)).symm.trans (hj a)
  have b := a.map j f hf
  refine ⟨r.map f, f ∘ l, Chain.map f ∘ e, f ∘ v, b.map_eq, b.rep, b.line, ?_⟩
  rw [← b.tw_eq]
  refine ⟨b.repW, b.hasNoResidualInvariants_of_representedAt, he.map j f hf, pure.map f, fun n Q c => ?_⟩
  obtain ⟨M⟩ := a.model hρ hγ c
  obtain ⟨M', hM⟩ := a.delta_map M j f hf
  obtain ⟨u, k⟩ := s n Q c M
  refine b.serves_of hρ hγ c (he.map j f hf) (.refl _) M' (u.map f.toMonoidHom) ((congrArg _ ?_).mp (k.map f))
  rw [hM]; exact funext fun _ => map_mul f _ _

end ArtinSoluble.L.Rep
