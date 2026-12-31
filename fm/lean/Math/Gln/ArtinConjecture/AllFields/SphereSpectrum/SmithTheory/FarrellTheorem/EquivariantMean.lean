import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.SmithTheory.Far
open ArtinSoluble.Z.K
variable {R Γ B I : Type} [CommRing R] [Group Γ] [AddCommGroup B] [Module R B] [MulAction Γ I] (ρ : Representation R Γ B) (S : AddSubgroup B)

structure Mean : Prop where
  smul : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S
  mean : ∃ m : (Γ → B) →+ B, (∀ f, m f ∈ S) ∧ (∀ b ∈ S, m (fun _ => b) = b) ∧ ∀ γ f, m (fun g => ρ γ (f (γ⁻¹ * g))) = ρ γ (m f)

def Van (r : ℕ) : Prop := ∀ z : List Γ → B, Equivariant ρ z → (∀ s, s.length = r + 2 → z s ∈ S) → (∀ s, s.length = r + 3 → cob z s = 0) →
  ∃ w, Equivariant ρ w ∧ (∀ s, w s ∈ S) ∧ ∀ s, s.length = r + 2 → cob w s = z s

variable {ρ S} {N Z : AddSubgroup B}

theorem Mean.van (h : Mean ρ S) (r) : Van ρ S r := by
  obtain ⟨m, mem, const, smul⟩ := h.mean
  refine fun z h1 h2 h3 => ⟨fun s => m fun g => z (g :: s), fun γ s => ?_, fun s => mem _, fun s l => ?_⟩
  · rw [← smul]; simp [← h1 γ]
  · rw [← map_cob m, ← const _ (h2 s l)]; congr 1; ext g
    rw [cob_apply]; exact (sub_eq_zero.1 (h3 (g :: s) (by simpa))).symm

theorem Mean.norm (h : Mean ρ S) {P : Type} [Group P] [Fintype P] (ι : P →* Γ) (inj : Function.Injective ι) {x} (hx : x ∈ S)
    (fix : ∀ g, ρ (ι g) x = x) : ∃ y ∈ S, ∑ g, ρ (ι g) y = x := by
  obtain ⟨m, mem, const, smul⟩ := h.mean
  let _ := MulAction.compHom Γ ι
  obtain ⟨fr, hfr⟩ : ∃ fr : Γ → P, ∀ g γ, fr (ι g * γ) = g * fr γ :=
    exists_frame (Γ := P) (I := Γ) fun g γ (e : ι g * γ = γ) => inj (by simpa using e)
  refine ⟨m fun γ => if fr γ = 1 then x else 0, mem _, .trans ?_ (const x hx)⟩
  simp only [← smul, ← map_sum, ← map_inv, hfr]
  congr 1; ext γ; simp [apply_ite (ρ _), fix, inv_mul_eq_one]

theorem Van.shift {r} {D : B →+ B} (hZ : Van ρ (S ⊓ N.comap D) (r + 1)) (hD : ∀ γ b, D (ρ γ b) = ρ γ (D b)) (hS : Mean ρ S) (hN : Mean ρ N)
    (mem : ∀ b, b ∈ Z ↔ ∃ a ∈ S, b - D a ∈ N) : Van ρ Z r := by
  intro z h1 h2 h3
  obtain ⟨y, y1, y2⟩ : ∃ y : List Γ → B, Equivariant ρ y ∧ ∀ s, s.length = r + 2 → y s ∈ S ∧ z s - D (y s) ∈ N := by
    choose! y y1 y2 using fun s l => (mem _).1 (h2 s l)
    refine ⟨fun s => s.casesOn 0 fun g t => ρ g (y ((g :: t).map (g⁻¹ • ·))), ?_, ?_⟩
    · rintro γ (_ | ⟨g, t⟩) <;> simp [Function.comp_def, mul_assoc]
    · rintro (_ | ⟨g, t⟩) l
      · simp at l
      · have := hN.smul g _ (y2 ((g :: t).map (g⁻¹ • ·)) (by simpa using l))
        rw [h1] at this
        exact ⟨hS.smul _ _ (y1 _ (by simpa using l)), by simpa [hD] using this⟩
  obtain ⟨u, u1, u2, u3⟩ := hZ (cob y) y1.cob (fun s l => AddSubgroup.mem_inf.2 ⟨cob_mem fun t _ _ => (y2 t (by omega)).1, by
    simpa [cob_sub, h3 s l, map_cob] using cob_mem (s := s) fun t _ _ => (y2 t (by omega)).2⟩) fun _ _ => cob_cob
  obtain ⟨w, w1, w2, w3⟩ := hS.van r (fun s => y s - u s) (fun γ s => by simp only [y1 γ, u1 γ, map_sub])
    (fun s l => sub_mem (y2 s l).1 (u2 s).1) fun s l => by simp [cob_sub, u3 s l]
  obtain ⟨v, v1, v2, v3⟩ := hN.van r (fun s => z s - D (y s) + D (u s))
    (fun γ s => by simp only [y1 γ, u1 γ, h1 γ, hD, map_sub, map_add]) (fun s l => add_mem (y2 s l).2 (u2 s).2)
    fun s l => by simp [cob_sub, cob_add, ← map_cob, u3 s l, h3 s l]
  exact ⟨fun s => D (w s) + v s, fun γ s => by simp only [w1 γ, v1 γ, hD, map_add],
    fun s => (mem _).2 ⟨_, w2 s, by simpa using v2 s⟩, fun s l => by rw [cob_add, ← map_cob, w3 s l, v3 s l, map_sub]; abel⟩

theorem Van.exists_invariant (h : Van ρ S 0) {c : B} (hc : ∀ γ, ρ γ c - c ∈ S) : ∃ z ∈ S, ∀ γ, ρ γ (c - z) = c - z := by
  let y : List Γ → B := fun s => s.casesOn 0 fun g t => t.casesOn (ρ g c) fun _ _ => 0
  have y1 : Equivariant ρ y := by rintro γ (_ | ⟨g, _ | _⟩) <;> simp [y]
  obtain ⟨w, w1, w2, w3⟩ := h (cob y) y1.cob (by
    rintro (_ | ⟨g, _ | ⟨g', _ | _⟩⟩) - <;> simp [y, cob_cons]
    simpa using sub_mem (hc g') (hc g)) fun _ _ => cob_cob
  refine ⟨w [1], w2 _, fun γ => ?_⟩
  have : w [γ] - w [1] = ρ γ c - c := by simpa [cob_cons, y] using w3 [1, γ]
  rw [map_sub, ← w1, sub_eq_sub_iff_sub_eq_sub]; simpa using this.symm

theorem mean_pi {S : List I → AddSubgroup B} (hS : ∀ γ s, ∀ b ∈ S s, ρ γ b ∈ S (s.map (γ • ·)))
    (h : ∀ s, ∃ m : (Γ → B) →+ B, (∀ f, m f ∈ S s) ∧ (∀ b ∈ S s, m (fun _ => b) = b) ∧
      ∀ γ : Γ, s.map (γ • ·) = s → ∀ f, m (fun g => ρ γ (f (γ⁻¹ * g))) = ρ γ (m f)) : Mean (cochainRep ρ I) (.pi .univ S) := by
  obtain ⟨o, ho, hg⟩ : ∃ o : List I → List I, (∀ (γ : Γ) s, o (s.map (γ • ·)) = o s) ∧ ∀ s, ∃ γ : Γ, (o s).map (γ • ·) = s := by
    let _ : MulAction Γ (List I) :=
      { smul := fun γ s => s.map (γ • ·)
        one_smul := fun s => show s.map _ = s by simp
        mul_smul := fun a b s => show s.map _ = (s.map _).map _ by simp [mul_smul] }
    exact ⟨fun s => (Quotient.mk (MulAction.orbitRel Γ _) s).out, fun γ s => congrArg _ (Quotient.sound ⟨γ, rfl⟩),
      fun s => (MulAction.orbitRel Γ (List I)).symm (Quotient.mk_out s)⟩
  choose g hg using hg
  choose m mem const smul using h
  have hg' (s : List I) : s.map ((g s)⁻¹ • ·) = o s := by simpa [Function.comp_def] using congrArg (List.map ((g s)⁻¹ • ·)) (hg s).symm
  refine ⟨fun γ c hc s _ => ?_, .mk' (fun f s => ρ (g s) (m (o s) fun δ => ρ (g s)⁻¹ (f (g s * δ) s))) fun a b => ?_, fun f s _ => ?_, fun c hc => ?_,
    fun γ f => ?_⟩
  · simpa [cochainRep_apply, Function.comp_def] using hS γ _ _ (hc (s.map (γ⁻¹ • ·)) trivial)
  · ext s; simp only [Pi.add_apply]; rw [← map_add, ← map_add]; congr 2; ext; simp
  · have := hS (g s) (o s); rw [hg] at this; exact this _ (mem _ _)
  · ext s; simp [const (o s) _ (hg' s ▸ hS (g s)⁻¹ s _ (hc s trivial))]
  · ext s
    simp only [cochainRep_apply, AddMonoidHom.mk'_apply, ho]
    have a := hg (s.map (γ⁻¹ • ·)); rw [ho] at a
    generalize g (s.map (γ⁻¹ • ·)) = k at a
    have := smul (o s) ((g s)⁻¹ * γ * k) (by simpa [Function.comp_def, mul_smul, hg'] using congrArg (List.map (((g s)⁻¹ * γ) • ·)) a)
      fun δ => ρ k⁻¹ (f (k * δ) (s.map (γ⁻¹ • ·)))
    simpa [mul_assoc] using congrArg (ρ (g s)) this

end ArtinAllFields.SphereSpectrum.SmithTheory.Far
