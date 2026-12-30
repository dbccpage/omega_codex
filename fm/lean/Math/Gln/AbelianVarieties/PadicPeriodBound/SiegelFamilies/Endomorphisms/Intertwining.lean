import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.Localisation

open Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.B
variable {q n n' g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ} {Y' : Amb q n' g κ}

theorem norm_sub_pow_lt_one_of_unit_mul (o : ‖(1 : Y.A)‖ = 1) {F : Amb.Hm Y Y} (hF : ∀ x, ‖F x‖ ≤ ‖x‖) {h v x : Y.A} (e : v * h = 1) (nv : ‖v‖ ≤ 1) (nx : ‖x‖ ≤ 1)
    (a : ‖F h - h ^ q‖ < 1) (b : ‖F (h * x) - (h * x) ^ q‖ < 1) : ‖F x - x ^ q‖ < 1 := by
  have e' : v ^ q * h ^ q = 1 := by rw [← mul_pow, e, one_pow]
  have : F x - x ^ q = v ^ q * ((F (h * x) - (h * x) ^ q) + -F x * (F h - h ^ q)) := by
    rw [map_mul, mul_pow]; linear_combination (x ^ q - F x) * e'
  rw [this]
  exact (nml ((ub o).pow_mem nv q)).trans_lt (norm_add_lt_one_of_lt_one₅ b ((nml (by simpa using (hF x).trans nx)).trans_lt a))

theorem nat_w (hN : NatRow) (ok : Y.Ok) (ok' : Y'.Ok) (e : ℤ_[q] ≃+* Y.X.L) (e' : ℤ_[q] ≃+* Y'.X.L) (φ : Amb.Hm Y Y') (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (N T T' : Mx g ℤ_[q]) (hz : ∀ k l, N (zi k) (wi l) = 0)
    (ju : ∀ i j t, Y'.X.d t (φ (Y.X.u i j)) = ∑ s, φ (Y.X.d s (Y.X.u i j)) * e' (N s t))
    (jp : ∀ i k t, Y'.X.d t (φ (Y.X.ph i k)) = ∑ s, φ (Y.X.d s (Y.X.ph i k)) * e' (N s t))
    {β : Type} [Fintype β] (i : β → κ → κ) (h v : β → κ → Y'.A) (hB : ∀ b j, h b j ∈ Y'.X.B {j}) (nv : ∀ b j, ‖v b j‖ ≤ 1) (hv : ∀ b j, v b j * h b j = 1)
    (cov : ∀ j, ∃ c : β → Y'.A, (∀ b, c b ∈ Y'.X.G {j}) ∧ ∑ b, c b * h b j = 1)
    (hu : ∀ b j k, h b j * φ (Y.X.u (i b j) k) ∈ Y'.X.B {j}) (hp : ∀ b j k, h b j * φ (Y.X.ph (i b j) k) ∈ Y'.X.G {j})
    {F : κ → Amb.Hm Y Y} {F' : κ → Amb.Hm Y' Y'} (fr : Amb.Fr F) (fr' : Amb.Fr F') (hT : Amb.Has F (T.map fun x => (e x).1))
    (hT' : Amb.Has F' (T'.map fun x => (e' x).1)) : N * T' = T * N := by
  have o := ok'.odd.2.1
  obtain ⟨j₀⟩ := ok.rules.1.coc.1
  let E : ℤ_[q] →+* Y.A := Y.X.L.subtype.comp e.toRingHom
  let E' : ℤ_[q] →+* Y'.A := Y'.X.L.subtype.comp e'.toRingHom
  have nE : ∀ x, ‖E x‖ ≤ 1 := fun x => ok.sat.1.2.1 _ (e x).2
  have nE' : ∀ x, ‖E' x‖ ≤ 1 := fun x => ok'.sat.1.2.1 _ (e' x).2
  have eL : ∀ x ∈ Y.X.L, ∃ y, x = E y := fun x hx => ⟨e.symm ⟨x, hx⟩, by simp [E]⟩
  have a1 : ∀ x, φ (E x) = E' x := padicInt_ringHom_ext_of_norm_le_one₂ (φ.comp E) E' (fun x => (hφ _).trans (nE x)) nE'
  have a2 : ∀ j x, F j (E x) = E x := fun j => padicInt_ringHom_ext_of_norm_le_one₂ ((F j).comp E) E (fun x => ((fr.1 j).1.1 _).trans (nE x)) nE
  have a3 : ∀ j x, F' j (E' x) = E' x := fun j => padicInt_ringHom_ext_of_norm_le_one₂ ((F' j).comp E') E' (fun x => ((fr'.1 j).1.1 _).trans (nE' x)) nE'
  have mp : Amb.Mp φ := ⟨hφ, fun x hx => by obtain ⟨y, rfl⟩ := eL x hx; rw [a1]; exact (e' y).2⟩
  have hG := fun b j => localisation_B_le_G ok' _ (hB b j)
  have pw : ∀ j j', ∀ x ∈ Y'.X.B {j'}, ‖F' j x - x ^ q‖ < 1 := fun j j' x hx => (fr'.2 j).2.2 x (B_univ ok' j' hx)
  have key := hN q n n' g κ Y Y' ok ok' (β × κ) (fun a => i a.1 a.2) Prod.snd (fun a => loc (Y'.X.G {a.2}) (v a.1 a.2)) φ (N.map E') F F' _ _
    ⟨?_, fun a => sat_loc o (satG ok' _) (hG _ _) (hv _ _) (nv _ _), fun x hx j => ?_⟩ mp (jac_gen ok ok' mp ju jp) (fun s t => (e' _).2)
    (fun k l => by rw [map_apply, hz, map_zero]) hT hT' (fun ⟨b, j⟩ => ⟨le_loc, ?_, ?_, fun x hx => ?_, fun k l => ?_⟩) j₀
  · refine map_injective (f := E') (Subtype.val_injective.comp e'.injective) ?_
    simp only [Matrix.map_mul]
    convert key using 2 <;> ext s t <;> first | exact (a3 _ _).symm | exact (a1 _).symm | rfl
  · obtain ⟨c, -, hc⟩ := cov j₀
    cases isEmpty_or_nonempty β
    · simp [← hc] at o
    · exact ⟨Classical.arbitrary β, j₀⟩
  · obtain ⟨c, h1, h2⟩ := cov j
    exact cov_loc (satG ok' j) (hG · j) (hv · j) h1 h2 fun b => hx (b, j)
  · refine loc_le (V := (loc _ _).comap (F' j)) (cl_loc.preimage (cont_of (fr'.1 j).1.1)) (fun x hx => le_loc ((fr'.1 j).2.1 x hx)) ?_
    have e1 : v b j ^ q * h b j ^ q = 1 := by rw [← mul_pow, hv, one_pow]
    have e2 : F' j (v b j) * F' j (h b j) = 1 := by rw [← map_mul, hv, map_one]
    have := inv_mem cl_loc (w' := h b j ^ q * F' j (v b j)) (mul_mem (pow_mem (v_loc (v := v b j)) q) (le_loc ((fr'.1 j).2.1 _ (hG b j))))
      (by rw [norm_sub_rev]; nth_rewrite 1 [← e1]; rw [← mul_sub]; exact (nml ((ub o).pow_mem (nv b j) q)).trans_lt (pw j j _ (hB b j)))
      (by linear_combination (F' j (v b j) * F' j (h b j)) * e1 + e2)
    have t := mul_mem (pow_mem (v_loc (v := v b j)) q) this
    rwa [← mul_assoc, e1, one_mul] at t
  · refine G_le ok (V := (loc _ _).comap φ) (cl_loc.preimage (cont_of hφ)) (fun x hx => le_loc (localisation_B_le_G ok' _ (localisation_L_le_B ok' _ (mp.2 x hx)))) ?_ ?_
    · rintro _ rfl k
      exact loc_of (hv b j) 1 ((pow_one (h b j)).symm ▸ localisation_B_le_G ok' _ (hu b j k))
    · rintro _ rfl k
      exact loc_of (hv b j) 1 ((pow_one (h b j)).symm ▸ hp b j k)
  · obtain ⟨y, rfl⟩ := eL x hx
    simp only [RingHom.comp_apply, a1, a2, a3]
  · have nφ := fun k l => (hφ _).trans (nu ok k l)
    have hF' := (fr'.1 j).1.1
    have p1 : ∀ k, ‖F' j (φ (Y.X.u (i b j) k)) - φ (Y.X.u (i b j) k) ^ q‖ < 1 := fun k =>
      norm_sub_pow_lt_one_of_unit_mul o hF' (hv b j) (nv b j) (nφ _ _) (pw j j _ (hB b j)) (pw j j _ (hu b j k))
    have p2 := norm_sub_pow_lt_one_of_unit_mul o hF' (v := φ (Y.X.u k (i b j))) (by rw [← map_mul, ok.rules.1.coc.2.2, ok.rules.1.coc.2.1, map_one]) (nφ _ _) (nφ k l) (p1 k)
      (by rw [← map_mul, ok.rules.1.coc.2.2]; exact p1 l)
    have p3 := (hφ _).trans_lt ((fr.2 (i b j)).2.2 _ (uB ok (Set.mem_univ k) l))
    rw [norm_sub_rev] at p2
    simpa using norm_add_lt_one_of_lt_one₅ p3 p2

end MumfordTateTateForms.LG.LevelRing.B
