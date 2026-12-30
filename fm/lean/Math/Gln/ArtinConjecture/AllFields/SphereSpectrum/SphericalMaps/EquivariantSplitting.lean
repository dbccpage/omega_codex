import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
open scoped Classical
namespace ArtinAllFields.SphereSpectrum
open ArtinAllFields.Ch ArtinAllFields.Ch.Sys
variable {R N Γ G I A : Type} [Field R] [Group N] [Group Γ] [Group G] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A} {ι : N →* Γ} {q : Γ →* G}

theorem exists_split_cover (v : Φ.Valid) (w : (Φ.res ι).Valid) (z : ∀ γ, q (ι γ) = 1) (τ : Representation R G (Φ.res ι).Ch) (hom : ∀ γ, IsHom 0 (τ (q γ)))
    (τof : ∀ γ s a, τ (q γ) ((Φ.res ι).of s a) = (Φ.res ι).of (s.map (Φ.act γ)) (Φ.ρ γ a)) {g : ℕ} (ex : ∀ n < g, ExactAt (Φ.res ι).Ch (n : ℕ))
    (n) (l : n ≤ g) : ∃ H : Module.End R (Φ.res ι).Ch, (∀ x, H x ∈ DifferentialGrading.X (n : ℕ)) ∧ (∀ γ x, H (τ (q γ) x) = τ (q γ) (H x)) ∧
      ∀ x ∈ DifferentialGrading.X (n : ℕ), d (H (d x)) = d x := by
  induction n with
  | zero => exact ⟨0, fun _ => zero_mem _, by simp, fun x m => by simpa [w.isDifferentialGraded₂.neg, eq_comm] using w.isDifferentialGraded₂.d_mem m⟩
  | succ n ih =>
    obtain ⟨H, deg, eqv, k⟩ := ih (by omega)
    let T := 1 - H * D _
    let p (s : List I) a y := y ∈ DifferentialGrading.X (n + 1) ∧ (s.length = n + 1 → d y = T (of _ s a))
    obtain ⟨F, nil, lin, Fe, hF⟩ := v.exists_eqv (τ.comp q) (fun s a y => p s a y ∧ (a ∈ Φ.null s → y = 0))
      (fun γ s a m y ⟨u, u'⟩ => ⟨⟨by simpa using (hom γ).deg u.1, fun l => by simp [← τof, (hom γ).comm, u.2 (by simpa using l), T, eqv]⟩, fun k => by
        have := v.null_act γ⁻¹ _ _ k
        rw [v.list_inv, ← v.ρ_mul, inv_mul_cancel, v.ρ_one] at this
        rw [u' this, map_zero]⟩) fun s e => by
      refine LinOn.exists_of_rel inferInstance (p s) (fun r a ha b hb x y u u' => ⟨add_mem (w.isDifferentialGraded₂.smul_mem r u.1) u'.1, fun l => ?_⟩)
        (fun a _ m => ⟨zero_mem _, fun _ => by rw [of_null (Φ := Φ.res ι) m, map_zero, map_zero]⟩) fun a m => ?_
      · simp only [((Φ.res ι).isCo_of.lin s).comb r ha hb, map_add, d_smul, map_smul, u.2 l, u'.2 l]
      by_cases ls : s.length = n + 1; swap; exact ⟨0, zero_mem _, fun e => (ls e).elim⟩
      have m : (Φ.res ι).of s a ∈ DifferentialGrading.X n := of_mem (by omega)
      have m' : T (of _ s a) ∈ DifferentialGrading.X n := sub_mem m (deg _)
      exact (w.isDifferentialGraded₂.exists_homog m' (ex n (by omega) _ m' (by simp [T, k _ m]))).imp fun _ u => ⟨u.1, fun _ => u.2⟩
    have co : (Φ.res ι).IsCo F := ⟨nil, lin, fun s a m k => if e : s = [] then e ▸ nil a else (hF s e a m).2 k,
      fun γ s a _ _ => (Fe (ι γ) s a).trans (by simp [z])⟩
    refine ⟨desc _ F, Ch.ind' (by simp) (fun s e a m => ?_) fun x y a b => by simpa only [map_add] using add_mem a b,
      fun γ => Ch.ind (fun s a m => ?_) fun x y a b => by simp only [map_add, a, b], fun x m => ?_⟩
    rotate_left
    · rw [co.desc_of m]; exact (hF s e a m).1.1
    · rw [τof, co.desc_of m, co.desc_of (v.sub_act γ s a m)]; exact Fe γ s a
    · refine (sub_eq_zero.1 <| mem_of_deg (S := ⊥) (D _ * desc _ F - T) (fun s a m l => sub_eq_zero.2 ?_) (w.isDifferentialGraded₂.d_mem m)).trans ?_
      · exact (congrArg d (co.desc_of m)).trans ((hF s (List.ne_nil_of_length_pos (by omega)) a m).1.2 (by omega))
      · change _ - H (d (d x)) = _; rw [w.isDifferentialGraded₂.dd, map_zero, sub_zero]; rfl

end ArtinAllFields.SphereSpectrum
