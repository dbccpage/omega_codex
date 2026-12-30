import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Products
import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.PotentiallyUnramifiedFinite
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.LongOrbits
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.SplitPrimes.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.LineCharacter
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.TateLineIsHodge

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem gl_block {S T : Type} [CommRing S] [Fintype T] [DecidableEq T] {m : ℕ}
    (q : Fin n × T ≃ Fin m) (B : T → Mat S n) (t : T) :
    glPi S (fun a => q (a, t)) * reindex q q (blockDiagonal B) = B t * glPi S fun a => q (a, t) := by
  rw [glPi_mul]
  ext a b
  obtain ⟨⟨b, t'⟩, rfl⟩ := q.surjective b
  by_cases h : t = t' <;> simp [glPi, Matrix.mul_apply, blockDiagonal_apply, h]

theorem gl_right {S : Type} [CommRing S] {m : ℕ} {ι : Fin n → Fin m} (hι : Function.Injective ι)
    {ρ : Mat S n} (h : IsUnit ρ.det) : ρ⁻¹ * glPi S ι * ((glPi S ι)ᵀ * ρ) = 1 := by
  have : glPi S ι * (glPi S ι)ᵀ = 1 := by
    rw [glPi_mul]
    ext a a'
    simp [glPi, Matrix.one_apply, eq_comm, hι.eq_iff]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (glPi _ _), this, Matrix.one_mul, nonsing_inv_mul _ h]

theorem gl_inter {S T : Type} [CommRing S] [Fintype T] [DecidableEq T] {m : ℕ}
    (q : Fin n × T ≃ Fin m) (B : T → Mat S n) (t : T) {ρ R : Mat S n} (h : IsUnit ρ.det)
    (k : B t * ρ = ρ * R) : ρ⁻¹ * glPi S (fun a => q (a, t)) * reindex q q (blockDiagonal B)
      = R * (ρ⁻¹ * glPi S fun a => q (a, t)) := by
  have e3 : ρ⁻¹ * B t = R * ρ⁻¹ := by
    rw [← mul_nonsing_inv_cancel_right ρ (B t) h, k, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ h]
  rw [Matrix.mul_assoc, gl_block, ← Matrix.mul_assoc, e3, Matrix.mul_assoc]

theorem map_reindex_blockDiagonal {R S T : Type} [CommRing R] [CommRing S] [DecidableEq T] {m : ℕ} (f : R →+* S)
    (q : Fin n × T ≃ Fin m) (B : T → Mat R n) (B' : T → Mat S n) (h : ∀ t, (B t).map f = B' t) :
    (reindex q q (blockDiagonal B)).map f = reindex q q (blockDiagonal B') := by
  rw [← funext h, ← blockDiagonal_map _ _ (map_zero f)]
  rfl

theorem gl_one {S : Type} [CommRing S] {m : ℕ} (P : Matrix (Fin n) (Fin m) S) {ρ : Mat S n}
    (h : ρ = 1) : ρ⁻¹ * P = P := by rw [h, inv_one, Matrix.one_mul]

theorem gl_coe {l : ℕ} [Fact l.Prime] {T : Type} [Fintype T] [DecidableEq T] (f : T → ℤ_[l]) (t : T) :
    (f t : ℚ_[l]) * ∏ q : {q // q ≠ t}, (f q : ℚ_[l]) = ((∏ q, f q : ℤ_[l]) : ℚ_[l]) :=
  ((map_prod (PadicInt.Coe.ringHom (p := l)) f _).trans
    (Fintype.prod_eq_mul_prod_subtype_ne (fun q => (f q : ℚ_[l])) t)).symm

theorem Pt.line (all : ∀ (g : ℕ) (y : Pt g), TensorAll y.X (FrameComplexStructure₅ y.k)) (ht : ∀ (g : ℕ) (y : Pt g), HodgeTateValue y)
    (z : Pt g) (hz : HasConj z) (l : ℕ)
    [Fact l.Prime] (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] :
    Line {R | ∃ γ, Opn F γ ∧ Lim z.X l γ R} (FrameComplexStructure₅ z.k) := by
  classical
  intro T _ d e H
  have dz : ∀ t X, e t = 0 → ∀ c : ℚ_[l], der X (e t) = c • e t := fun t X h c => by
    rw [h]
    funext I
    simp [der]
  by_cases h0 : ∀ t, e t = 0
  · exact ⟨⟨0, fun t => Or.inl (h0 t)⟩, _, gl_mem_kill (FrameComplexStructure₅ z.k) id,
      fun X _ => ⟨0, fun t => dz t _ (h0 t) _⟩⟩
  obtain ⟨t₀, h₀⟩ := not_forall.1 h0
  haveI := z.fin
  obtain ⟨N, hN, le, st⟩ := gl_stable (F ⊔ z.K) inferInstance
  haveI : NumberField N := ⟨⟩
  haveI : Countable N := Countable.of_equiv _ (Module.finBasis ℚ N).equivFun.toEquiv.symm
  have H' : ∀ γ R, Opn N γ → Lim z.X l γ R → ∃ c : ℚ_[l], ∀ t, ev (e t) R = c • e t :=
    fun γ R a b => H R ⟨γ, fun x hx => a x (le (le_sup_left (a := F) (b := z.K) hx)), b⟩
  obtain ⟨ψ, hψ, sp₀⟩ := gl_psi z.cont (le_sup_right.trans le) h₀
    fun γ R a b => (H' γ R a b).imp fun c hc => hc t₀
  have sp : ∀ γ R, Opn N γ → Lim z.X l γ R → ∀ t,
      ev (e t) R = (ψ γ.toRingEquiv : ℚ_[l]) • e t := fun γ R a b t => by
    obtain ⟨c, hc⟩ := H' γ R a b
    rw [hc t, smul_left_injective ℚ_[l] h₀ ((hc t₀).symm.trans (sp₀ γ R a b))]
  let q₁ : N →+* ℂ := N.val.toRingHom
  have fam : ∀ q : N →+* ℂ, ∃ (s : ℂ ≃+* ℂ) (z' : Pt g) (ρ : Mat ℚ_[l] (g + g)),
      (∀ x : N, s x = q x) ∧ (q = q₁ → z'.k = z.k ∧ ρ = 1) ∧ IsUnit ρ ∧
      ∀ γ' : ℂ ≃ₐ[z'.K] ℂ, ∃ γ : ℂ ≃ₐ[z.K] ℂ, (∀ x, s (γ x) = γ' (s x)) ∧
        ∀ R R', Lim z.X l γ R → Lim z'.X l γ' R' → R' * ρ = ρ * R := fun q => by
    by_cases hq : q = q₁
    · subst hq
      exact ⟨1, z, 1, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, isUnit_one, fun γ => ⟨γ, fun _ => rfl,
        fun R R' a b => by rw [gl_lim_unique a b, mul_one, one_mul]⟩⟩
    · obtain ⟨s, hs⟩ := ext_hom q₁ q
      obtain ⟨z', hz'⟩ := hz s
      obtain ⟨ρ, h1, h2⟩ := hz' l
      exact ⟨s, z', ρ, hs, fun h => (hq h).elim, h1, h2⟩
  choose s zz ρ hs h1 hu hc using fam
  haveI : Nonempty (N →+* ℂ) := ⟨q₁⟩
  obtain ⟨g', y, b, hJ, hy⟩ := Pt.prod zz
  obtain ⟨hΨ, inv⟩ := gl_prod st hψ s hs
  let A : (N →+* ℂ) → Matrix (Fin (g + g)) (Fin (g' + g')) ℚ_[l] := fun q =>
    (ρ q)⁻¹ * glPi _ fun a => b (a, q)
  have inj : ∀ q, Function.Injective fun a => b (a, q) := fun q a a' h =>
    (Prod.ext_iff.1 (b.injective h)).1
  have hd : ∀ q, IsUnit (ρ q).det := fun q => (isUnit_iff_isUnit_det _).1 (hu q)
  have ne : ∀ q t, e t ≠ 0 → glEv (e t) (A q) ≠ 0 := fun q t h => by
    exact glEv_ne (gl_right (inj q) (hd q)) h
  have eig : ∀ γ, Opn N γ → ∀ R, Lim y.X l γ R → ∀ q t, ev (glEv (e t) (A q)) R
      = (ψ ((s q)⁻¹ * γ.toRingEquiv * s q) : ℚ_[l]) • glEv (e t) (A q) := by
    intro γ hγ R hR q t
    obtain ⟨δ, hδ, hr⟩ := hy γ
    choose R' hR' using fun q => gl_lim_exists (l := l) (zz q).X (δ q)
    have : R = reindex b b (blockDiagonal R') := by
      refine gl_lim_unique hR ?_
      choose R₀ a₁ a₂ using hR'
      exact ⟨reindex b b (blockDiagonal R₀), map_reindex_blockDiagonal (PadicInt.Coe.ringHom (p := l)) b _ _ a₁,
        fun ν => (map_reindex_blockDiagonal _ b _ _ fun q => a₂ q ν).trans
          (hr _ (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)).symm⟩
    obtain ⟨γ₀, a₁, a₂⟩ := hc q (δ q)
    obtain ⟨R₁, hR₁⟩ := gl_lim_exists (l := l) z.X γ₀
    have e1 : γ₀.toRingEquiv = (s q)⁻¹ * γ.toRingEquiv * s q := RingEquiv.ext fun x => by
      show γ₀ x = (s q).symm (γ (s q x))
      rw [RingEquiv.eq_symm_apply, a₁, hδ]
    have e2 : fixesSubfieldPointwise N γ₀.toRingEquiv := e1 ▸ fixesSubfieldPointwise.conj st (σ := γ.toRingEquiv) hγ _
    rw [← e1]
    refine glEv_eig ?_ (sp γ₀ R₁ e2 hR₁ t)
    rw [this]
    exact gl_inter b R' q (hd q) (a₂ _ _ hR₁ (hR' q))
  let V := tensorProductFamily fun q : {q // q ≠ q₁} => glEv (e t₀) (A q)
  obtain ⟨I', hI'⟩ : ∃ I, V I ≠ 0 := by
    choose I hI using fun q : {q // q ≠ q₁} => Function.ne_iff.1 (ne q t₀ h₀)
    exact ⟨fun p => I p.1 p.2, Finset.prod_ne_zero_iff.2 fun q _ => hI q⟩
  have Dne : ∀ t, e t ≠ 0 → tensorProductSum (glEv (e t) (A q₁)) V ≠ 0 := fun t h => by
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (ne q₁ t h)
    exact Function.ne_iff.2 ⟨Sum.elim I I', mul_ne_zero hI hI'⟩
  have Deig : ∀ t, EigOn y.X l N
      (fun γ => ((∏ q, ψ ((s q)⁻¹ * γ.toRingEquiv * s q) : ℤ_[l]) : ℚ_[l]))
      (tensorProductSum (glEv (e t) (A q₁)) V) := fun t γ hγ R hR => by
    have a := tensorProductFamily_eigenvector (u := fun q : {q // q ≠ q₁} => glEv (e t₀) (A q))
      (c := fun q => (ψ ((s q)⁻¹ * γ.toRingEquiv * s q) : ℚ_[l])) fun q => eig γ hγ R hR q.1 t₀
    exact (tensorProductSum_eigenvector (eig γ hγ R hR q₁ t) a).trans (congrArg (· • _)
      (gl_coe (fun q => ψ ((s q)⁻¹ * γ.toRingEquiv * s q)) q₁))
  let ι : Qb →+* PadicAlgCl l := (IsAlgClosed.lift : Qb →ₐ[ℚ] PadicAlgCl l).toRingHom
  obtain ⟨j, F₁, hF₁, k₁⟩ := ht g' y _ l ι N hN _ _ (Dne t₀ h₀) (Deig t₀)
  haveI := y.fin
  obtain ⟨F₂, hF₂, k₂⟩ := gl_char st hΨ inv ι j (F₁ ⊔ y.K) inferInstance fun σ _ a hi => by
    have := k₁ (algEquivOfFixingRingEquiv σ fun x hx => a x (le_sup_right (a := F₁) (b := y.K) hx))
      (fun x hx => a x (le_sup_left (a := F₁) (b := y.K) hx)) hi
    exact Subtype.ext (this.trans (PadicInt.coe_pow _ _).symm)
  have hod := fun t (h : e t ≠ 0) => gl_hodge (j := j) (all g' y) (Dne t h)
    ⟨N ⊔ F₂, inferInstance, fun γ hγ R hR => by
      have a : Opn N γ := fun x hx => hγ x (le_sup_left (a := N) (b := F₂) hx)
      have b := (congrArg Subtype.val (k₂ γ.toRingEquiv a
        fun x hx => hγ x (le_sup_right (a := N) (b := F₂) hx))).trans (PadicInt.coe_pow _ _)
      exact (Deig t γ a R hR).trans (congrArg (· • _) b)⟩
  refine ⟨⟨d t₀, fun t => or_iff_not_imp_left.2 fun h => ?_⟩,
    (fun X => X.submatrix (fun a => b (a, q₁)) fun a => b (a, q₁)) '' glKill (FrameComplexStructure₅ y.k), ?_, ?_⟩
  · have := (hod t h).1.trans (hod t₀ h₀).1.symm
    simpa only [Fintype.card_sum, Fintype.card_fin, add_left_inj] using this
  · convert gl_mem_kill (FrameComplexStructure₅ y.k) fun a => b (a, q₁) using 1
    ext a a'
    simp [hJ, (h1 q₁ rfl).1]
  · rintro _ ⟨X, hX, rfl⟩
    refine ⟨-der (X.map (↑)) V I' / V I', fun t => ?_⟩
    by_cases h : e t = 0
    · exact dz t _ h _
    funext I
    have := congrFun ((hod t h).2 X hX) (Sum.elim ((fun a => b (a, q₁)) ∘ I) I')
    have eA : A q₁ = glPi _ fun a => b (a, q₁) := by
      exact gl_one _ (h1 q₁ rfl).2
    rw [derivation_tensorProductSum, eA, gl_der_pi (inj q₁), glEv_pi (inj q₁), Pi.zero_apply] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hI']
    exact (eq_neg_of_add_eq_zero_left this).trans (by ring)

end MumfordTateTateForms
