import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.VectorPredicate
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.Axis
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Divisibility.Hartogs
namespace ArtinSoluble.L.Rep.Patch
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')

theorem exists_quot {R : Type} [CommRing R] [IsLocalRing R] {I : Ideal R} (h : I ≤ maximalIdeal R) :
    ∃ (R' : Type) (_ : CommRing R') (_ : IsLocalRing R') (π : R →+* R') (_ : IsLocalHom π), I ≤ RingHom.ker π ∧
      ∀ (C : Type) [CommRing C] (y : R →+* C), I ≤ RingHom.ker y → ∃ f : R' →+* C, f.comp π = y := by
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' h)
  exact ⟨R ⧸ I, _, .of_surjective' _ Ideal.Quotient.mk_surjective, _, .of_surjective _ Ideal.Quotient.mk_surjective, Ideal.mk_ker.ge,
    fun C _ y k => ⟨Ideal.Quotient.lift I y k, rfl⟩⟩

theorem exists_local {B : Type} [CommRing B] {I 𝔮 : Ideal B} [𝔮.IsPrime] (h : I ≤ 𝔮) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (x : B →+* R), I ≤ RingHom.ker x ∧ (maximalIdeal R).comap x = 𝔮 ∧
      ∀ (C : Type) [CommRing C] (y : B →+* C), I ≤ RingHom.ker y → (∀ a ∉ 𝔮, IsUnit (y a)) → ∃ f : R →+* C, f.comp x = y := by
  obtain ⟨R, _, _, π, _, k, u⟩ := exists_quot ((Ideal.map_mono h).trans (Localization.AtPrime.map_eq_maximalIdeal (I := 𝔮)).le)
  refine ⟨R, _, ‹_›, π.comp (algebraMap _ _), fun a ha => k (Ideal.mem_map_of_mem _ ha), ?_, fun C _ y hy hu => ?_⟩
  · ext a; simp [IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔮]
  obtain ⟨f, e⟩ := u C (IsLocalization.lift (M := 𝔮.primeCompl) fun a => hu a a.2) (Ideal.map_le_iff_le_comap.2 fun a ha => by simpa using hy ha)
  exact ⟨f, by rw [← RingHom.comp_assoc, e, IsLocalization.lift_comp]⟩

theorem exists_square {B B' k : Type} [CommRing B] [CommRing B'] [Field k] {I 𝔮 : Ideal B} [𝔮.IsPrime] (h : I ≤ 𝔮) {s : B →+* B'}
    (hs : Function.Surjective s) (hk : RingHom.ker s ≤ 𝔮) {z : B' →+* k} (hz : RingHom.ker z = I.map s) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (x : B →+* R), I ≤ RingHom.ker x ∧ (maximalIdeal R).comap x = 𝔮 ∧
      (∀ (C : Type) [CommRing C] (y : B →+* C), I ≤ RingHom.ker y → (∀ a ∉ 𝔮, IsUnit (y a)) → ∃ f : R →+* C, f.comp x = y) ∧
      ∃ (R' : Type) (_ : CommRing R') (_ : IsLocalRing R') (π : R →+* R') (_ : IsLocalHom π) (x' : B' →+* R') (f : R' →+* k),
        x'.comp s = π.comp x ∧ f.comp (π.comp x) = z.comp s := by
  obtain ⟨R, _, _, x, hI, hx, u⟩ := exists_local h
  obtain ⟨R', _, _, π, _, kπ, u'⟩ := exists_quot (Ideal.map_le_iff_le_comap.2 (hk.trans hx.ge))
  obtain ⟨x', e⟩ : ∃ x' : B' →+* R', x'.comp s = π.comp x :=
    ⟨s.liftOfSurjective hs ⟨π.comp x, fun a ha => kπ (Ideal.mem_map_of_mem _ ha)⟩, s.liftOfRightInverse_comp ..⟩
  have le : I.map s ≤ RingHom.ker x' := Ideal.map_le_iff_le_comap.2 fun a ha => congr($e a).trans ((congrArg π (hI ha)).trans π.map_zero)
  obtain ⟨f, hf⟩ := u k (z.comp s) (fun a ha => hz.ge (Ideal.mem_map_of_mem _ ha)) fun a ha => Ne.isUnit fun h0 =>
    ha (hx.le fun un => (un.map π).ne_zero (congr($e a).symm.trans (le (hz.le h0))))
  obtain ⟨f, rfl⟩ := u' k f (Ideal.map_le_iff_le_comap.2 fun a ha => congr($hf a).trans ((congrArg z ha).trans z.map_zero))
  exact ⟨R, _, ‹_›, x, hI, hx, u, R', _, ‹_›, π, ‹_›, x', f, e, hf⟩

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Lev D.K} {Λ B R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]
  [CommRing B] [CA.IsCNL B] [PComplete p B] [CommRing R] {γ : D.GK}

scoped instance : CA.IsCNL (Iwasawa Λ (Torus D.K.toSubgroup S.S)) := {}

theorem push_eq (f : Λ →+* B) [IsLocalHom f] : Fix.push D.B S S le_rfl subset_rfl f = (S.edge D.B).spec f := by
  unfold Fix.push Edge.spec
  congr 1
  ext g
  obtain ⟨g, rfl⟩ := toTorus_surjective g
  exact Fix.torus_map le_rfl subset_rfl _

theorem thru_le_ker {x : 𝔸 D.B Λ S →+* R} : thru Λ S (.range fun _ : Unit => γ) ≤ RingHom.ker x ↔ chi x γ = 1 := by
  rw [thru_le, forall_const, RingHom.mem_ker, x.map_sub, x.map_one, sub_eq_zero, Units.ext_iff]; rfl

variable {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

variable (S γ) in
structure OnAxis (θ : Sys D X.Λ) (ρ : Det D.GK (ZMod p) X.Λ) : Prop extends Hyp S θ ρ γ where
  laws : HeckeLaws X
  H_eq : θ.H = X.H
  isTrue : θ.IsTrue
  kuriharaIdentityOnAxis : θ.KuriharaIdentity ρ
  trace : ∀ g, Ideal.Quotient.mk X.𝔓 (ρ.trace g) = (X.V g).trace
  irr : ρ.IrreducibleAt ⊤ X.𝔓
  simple : (ρ.poly γ).derivative.eval 1 ∉ X.𝔓
  roomy : Roomy S γ
  var : AreTame S fun _ : Unit => (γ : 𝔾 p)
  sep : ∀ v ∈ S.S \ pPlaces p, Sep S (fun _ : Unit => γ) v

theorem OnAxis.exists_summand {θ ρ} (h : OnAxis (X := X) S γ θ ρ) {𝔮 : Ideal (𝔸 D.B X.Λ S)} [𝔮.IsPrime] (h𝔮 : 𝔮.comap (algebraMap X.Λ _) = X.𝔓)
    [IsLocalRing R] [Algebra (Iwasawa X.Λ (Torus D.K.toSubgroup S.S)) R] {y : 𝔸 D.B X.Λ S →+* R}
    (hj : ∀ a : Iwasawa X.Λ (Torus D.K.toSubgroup S.S), y (algebraMap _ _ a) = algebraMap _ R a) (hy : chi y γ = 1)
    (le : (maximalIdeal R).comap y ≤ 𝔮) :
    ∃ r l e a, Tied θ ρ γ (Iwasawa X.Λ (Torus D.K.toSubgroup S.S)) y r l e (plucker₂ a) ∧ ∃ I, IsUnit (plucker₂ a I) := by
  obtain ⟨k, _, z, hz, -, -, gen⟩ := exists_generic X.Λbar (g := fun _ : Unit => γ) h.var
  obtain ⟨R₁, _, _, x, hx, hm, u, R', _, _, π, _, x', f, sq, hf⟩ := exists_square (z := z)
    (((thru_le_ker.2 hy).trans (Ideal.ker_le_comap _)).trans le) (s := Fix.push D.B S S le_rfl subset_rfl (Ideal.Quotient.mk X.𝔓))
    (by rw [push_eq]; exact Edge.spec_surjective _ _ Ideal.Quotient.mk_surjective)
    (by rw [push_eq, Edge.ker_spec, Ideal.mk_ker]; exact Ideal.map_le_iff_le_comap.2 h𝔮.ge)
    (by
      rw [hz, thru, thru, Set.range_const, Ideal.map_span, Set.image_singleton, Set.image_singleton, Set.image_singleton, RingHom.map_sub,
        RingHom.map_one, Fix.push_univ]
      try rfl)
  let _ := (x.comp (algebraMap (Iwasawa X.Λ (Torus D.K.toSubgroup S.S)) _)).toAlgebra
  rw [← hm, Ideal.comap_comap] at h𝔮
  have irr : ρ.IrreducibleAt ⊤ ((maximalIdeal R₁).comap (x.comp (algebraMap X.Λ _))) := h𝔮.symm ▸ h.irr
  obtain ⟨r, l, e, v, det, rep, line, twRep, edgy, indep, pure, kurihara₂⟩ := h.kuriharaIdentityOnAxis.exists_vector h.isDet h.pivot h.branch h.roomy
    (thru_le_ker.1 hx) (.id _) (fun _ => rfl) irr (not_not.1 fun n => h.simple (h𝔮.le n))
  have t : Tied θ ρ γ _ x r l e v := ⟨h.toHyp, thru_le_ker.1 hx, det, det ▸ Det.irreducible_iff.2 (Det.irreducibleAt_map.2 irr), rep, line,
    twRep, edgy, indep, fun n Q hQ => by
      obtain ⟨M⟩ := nonempty_lModel h.tame hQ.toIsNew twRep (ℓ := fun _ => l) fun i => h.lines (thru_le_ker.1 hx) rep line hQ i
      exact (kurihara₂ n Q hQ M).elim fun u k => ⟨M, u, u.isUnit, k⟩⟩
  suffices un : ∃ I, IsUnit (v I) by
    obtain ⟨a, rfl⟩ := pure.exists_eq (Vec.half_pos h.tame.complex) (.inr un)
    obtain ⟨F, rfl⟩ := u R y (thru_le_ker.2 hy) fun a ha => not_not.1 fun n => ha (le n)
    refine ⟨r.map F, F ∘ l, Chain.map F ∘ e, a.map F, ?_⟩
    rw [Vec.pluckerVector_map]
    exact ⟨t.map (.id _) F hj, un.imp fun _ h => h.map F⟩
  let _ := (x'.comp (algebraMap (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) _)).toAlgebra
  have t' := t.map (Iwasawa.mapCoeff (Torus D.K.toSubgroup S.S) (Ideal.Quotient.mk X.𝔓)) π fun a =>
    congr($sq.symm _).trans (congrArg x' (by rw [push_eq]; simpa only [pow_zero, mul_one] using (S.edge D.B).spec_term (Ideal.Quotient.mk X.𝔓) a 0))
  obtain ⟨c, H⟩ := h.isTrue.isKur h.laws h.H_eq h.good h.tame.tame x' fun _ => rfl
  have ax : (axisRep S X θ.b).map x' = tw (π.comp x) θ.b (X.V.map (x'.comp (algebraMap _ _))) := by
    rw [← tw_map, ← sq]
    refine MonoidHom.ext fun g => ?_
    rw [tw_apply, tw_apply, x'.comp_apply, x'.comp_apply, Fix.push_univ]; rfl
  rw [ax, sq] at H
  refine (t'.exists_isUnit f (fun w hw => ?_) (fun g => ?_) H.1 H.2).imp fun _ => IsUnit.of_map π _
  · refine (gen w (h.sep w hw)).imp fun g k => ⟨k.1, fun P hP => ?_⟩
    rw [hf, RingHom.mem_ker, RingHom.comp_apply, Fix.push_at]
    exact k.2 _ (by simp [hP])
  rw [← Det.trace_of (r.map π), ← t'.det, Det.trace_map, ← sq, MatRep.map_apply, ← AddMonoidHom.map_trace, ← h.trace]
  exact congrArg x' (Fix.push_algebraMap ..).symm

end ArtinSoluble.L.Rep.Patch

