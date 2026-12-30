import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.MultiplicityOne

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Hecke

open Polynomial in
lemma quad (b c : ℂ) : b = ((X ^ 2 - C b * X + C c).roots.filter (· ≠ 0)).sum ∧
    c = if ((X ^ 2 - C b * X + C c).roots.filter (· ≠ 0)).card = 2 then ((X ^ 2 - C b * X + C c).roots.filter (· ≠ 0)).prod else 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (b ^ 2 - 4 * c)
  obtain ⟨u, v, rfl, rfl⟩ : ∃ u v, b = u + v ∧ c = u * v := ⟨(b + s) / 2, (b - s) / 2, by ring, by linear_combination (-1 / 4) * hs⟩
  have : (X ^ 2 - C (u + v) * X + C (u * v)).roots = {u} + {v} := by
    rw [show X ^ 2 - C (u + v) * X + C (u * v) = (X - C u) * (X - C v) by simp only [map_add, map_mul]; ring,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rw [this, Multiset.filter_add, Multiset.filter_singleton, Multiset.filter_singleton]
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv]

variable {κ : ArchimedeanType} {N M : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M} {f g h : ℍ → ℂ} {a b : ℕ → ℂ}
lemma alike_symm (h : Alike χ b ψ a) : Alike ψ a χ b := h.mono fun _ h hp => ⟨(h hp).1.symm, (h hp).2.symm⟩
lemma alike_trans {L} {θ : DirichletCharacter ℂ L} {c} (h : Alike χ b ψ a) (h' : Alike ψ a θ c) : Alike χ b θ c :=
  (h.and h').mono fun _ h hp => ⟨(h.2 hp).1.trans (h.1 hp).1, (h.2 hp).2.trans (h.1 hp).2⟩

variable [hκ : H κ] (hm : ∀ N (χ : DirichletCharacter ℂ N), 0 < N → St_main κ χ) (he : ∀ N (χ : DirichletCharacter ℂ N), 0 < N → St_eqn κ χ) (hu : St_uniq)
include he hu
lemma unique {e e' ξ ξ'} (F : Normal κ χ f b e ξ) (G : Normal κ ψ g a e' ξ') (h : Alike χ b ψ a) : N = M ∧ f = g := by
  obtain ⟨r, m, q, -⟩ := hu _ _ _ _ _ _ _ _ (he N χ F.pos f b e ξ F).1 (he M ψ G.pos g a e' ξ' G).1 (by
    rw [Alike, ← Nat.cofinite_eq_atTop] at h
    refine ((Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually h).mono fun p hp => ?_
    simp only [roots, (hp p.2).1, (hp p.2).2])
  refine ⟨by exact_mod_cast q, ?_⟩
  have s := (form_iff F.pos).1 F.form
  have s' := (form_iff G.pos).1 G.form
  have one {N} {χ : DirichletCharacter ℂ N} {f b e ξ} (F : Normal κ χ f b e ξ) : co κ f 1 = 1 := by
    obtain ⟨h1, c, hc, h2⟩ := F.coeff
    rw [co_eq hc, ← h1, h2]; simp
  have k (n : ℕ) (n0 : 0 < n) : co κ f n = co κ g n := sub_eq_zero.1 <| rec0 (N := 1) (c := co κ f - co κ g) (fun p hp _ => ⟨b p, χ p, by
    have r : roots χ b p = roots ψ a p := congrFun r ⟨p, hp⟩
    have q1 := quad (b p) (χ p)
    have q2 := quad (a p) (ψ p)
    unfold roots at r
    rw [r, ← q2.1, ← q2.2] at q1
    rw [map_sub, co_eig hp s (F.all p hp), q1.1, q1.2, co_eig hp s' (G.all p hp), smul_sub]⟩) (by simp [one F, one G]) n n0 (by simp)
  refine ex_ext (S_ex s) ?_
  convert S_ex s' using 1
  ext n
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> rcases n.eq_zero_or_pos with rfl | n0
  · exact (S_ex s).1.trans (S_ex s').1.symm
  · exact k n n0
  · exact (S_ex s).1.trans (S_ex s').1.symm
  rw [co_neg s (by positivity), co_neg s' (by positivity), F.parity.2, G.parity.2, co_smul _ s, co_smul _ s', Pi.smul_apply, Pi.smul_apply, k n n0]
  cases κ with
  | hol w => have : (ArchimedeanType.hol w).k ≠ 0 := by unfold ArchimedeanType.k; positivity
             simp [this]
  | maass t =>
    have := congrArg Multiset.sum m
    simp only [ArchimedeanType.shifts, Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero, mul_one] at this
    have : ((e % 2 : ℕ) : ℂ) = (e' % 2 : ℕ) := by linear_combination (1 / 2) * this
    have := Nat.cast_injective this
    have := F.parity.1
    have := G.parity.1
    rw [show e = e' by omega]

include hm
lemma source (F : IsEigen κ χ f a) : ∃ (M : ℕ) (ψ : DirichletCharacter ℂ M), ∃ g b e ξ, ∃ m : M ∣ N, DirichletCharacter.changeLevel m ψ = χ ∧
    Normal κ ψ g b e ξ ∧ Alike χ a ψ b ∧ f ∈ Submodule.span ℂ (dilateUpperHalfPlane g '' {d | M * d ∣ N}) := by
  have hN := F.pos
  have s := (form_iff hN).1 F.form
  let G : Set (ℍ → ℂ) := {h | ∃ (M d : ℕ) (m : M ∣ N), ∃ ψ g, M * d ∣ N ∧ DirichletCharacter.changeLevel m ψ = χ ∧ IsForm κ ψ g ∧ Pure κ ψ g ∧ h = dilateUpperHalfPlane g d}
  let Z : Submodule ℂ (ℍ → ℂ) := ⨅ (p : ℕ) (_ : p.Prime) (_ : ¬p ∣ N), (T κ χ p).eigenspace (a p)
  have mZ (f) : f ∈ Z ↔ ∀ p : ℕ, p.Prime → ¬p ∣ N → hecke κ χ f p = a p • f := by
    simp only [Z, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]; rfl
  have GS : Submodule.span ℂ G ≤ S κ χ := From_S hN _
  have f1 : f ∈ Submodule.span ℂ (G ∩ Z) := by
    have : f ∈ Submodule.span ℂ G := span_le hN s
    rw [← Set.inter_union_diff G Z, Submodule.span_union, Submodule.mem_sup] at this
    obtain ⟨x, hx, y, hy, e⟩ := this
    have yS := GS (Submodule.span_mono Set.diff_subset hy)
    have yZ : y ∈ Z := (Submodule.add_mem_iff_right _ (Submodule.span_le.2 Set.inter_subset_right hx)).1 (e ▸ (mZ f).2 F.eigen)
    have : y = 0 := eq_zero_of_ip_self_eq_zero₂ yS.1 (ip_eq_zero_of_mem_span (by
      rintro w ⟨c, nz⟩
      have wS := GS (Submodule.subset_span c)
      refine ⟨wS.1, by_contra fun n => nz ((mZ w).2 fun p hp hpN => ?_)⟩
      obtain ⟨M, d, m, ψ, g, hd, eχ, -, ⟨⟨a', nw⟩, -⟩, rfl⟩ := c
      have := gen_T hN m hd eχ nw.toIsEigen hp hpN
      rw [orth_T hp hpN yS wS n ((mZ y).1 yZ p hp hpN) this, this]) yS.1 hy)
    rwa [← e, this, add_zero]
  have k : ∀ w ∈ G ∩ Z, w ≠ 0 → ∃ (M : ℕ) (ψ : DirichletCharacter ℂ M), ∃ g b e ξ, ∃ m : M ∣ N, DirichletCharacter.changeLevel m ψ = χ ∧
      Normal κ ψ g b e ξ ∧ Alike χ a ψ b ∧ w ∈ Submodule.span ℂ (dilateUpperHalfPlane g '' {d | M * d ∣ N}) := by
    rintro _ ⟨⟨M, d, m, ψ, g, hd, eχ, -, pu, rfl⟩, z⟩ w0
    obtain ⟨x, b, e, ξ, n⟩ := one_step hm g pu
    have x0 : x ≠ 0 := left_ne_zero_of_smul n.ne
    have ed : dilateUpperHalfPlane (x • g) d = x • dilateUpperHalfPlane g d := rfl
    refine ⟨M, ψ, _, b, e, ξ, m, eχ, n, (eventually_gt_atTop N).mono fun p lt hp => ?_, (Submodule.smul_mem_iff _ x0).1 (Submodule.subset_span ⟨d, hd, ed⟩)⟩
    have hpN : ¬p ∣ N := Nat.not_dvd_of_pos_of_lt hN lt
    refine ⟨smul_left_injective ℂ (smul_ne_zero x0 w0) ?_, (chi_eq m eχ hp hpN).symm⟩
    exact (gen_T hN m hd eχ n.toIsEigen hp hpN).symm.trans ((mZ _).1 (Z.smul_mem x z) p hp hpN)
  obtain ⟨w, hw, w0⟩ : ∃ w ∈ G ∩ Z, w ≠ 0 := by
    by_contra! h
    exact F.ne ((Submodule.span_eq_bot.2 h).le f1)
  obtain ⟨M, ψ, g, b, e, ξ, m, eχ, n, al, -⟩ := k w hw w0
  refine ⟨M, ψ, g, b, e, ξ, m, eχ, n, al, Submodule.span_le.2 (fun w hw => ?_) f1⟩
  by_cases w0 : w = 0
  · exact w0 ▸ zero_mem _
  obtain ⟨M', ψ', g', b', e', ξ', m', eχ', n', al', r⟩ := k w hw w0
  obtain ⟨rfl, rfl⟩ := unique he hu n n' (alike_trans (alike_symm al) al')
  exact r

lemma split (F : IsEigen κ χ f a) : (∃ (x : ℂ), ∃ b e ξ, Normal κ χ (x • f) b e ξ ∧ Alike χ a χ b) ∨
    f ∈ Oldforms₂ κ χ ∧ ∃ M < N, ∃ (ψ : DirichletCharacter ℂ M), ∃ g b, IsEigen κ ψ g b ∧ Alike χ a ψ b := by
  obtain ⟨M, ψ, g, b, e, ξ, m, eχ, n, al, r⟩ := source hm he hu F
  rcases (Nat.le_of_dvd F.pos m).eq_or_lt with rfl | lt
  · rw [DirichletCharacter.changeLevel_self] at eχ
    subst eχ
    have : f ∈ Submodule.span ℂ {g} := Submodule.span_mono (by
      rintro _ ⟨d, hd, rfl⟩
      rw [show d = 1 from Nat.dvd_one.1 ((Nat.mul_dvd_mul_iff_left F.pos).1 (by simpa using hd)), dil_one]; rfl) r
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.1 this
    exact .inl ⟨y⁻¹, b, e, ξ, by rwa [inv_smul_smul₀ (left_ne_zero_of_smul F.ne)], al⟩
  · refine .inr ⟨Submodule.span_mono ?_ r, M, lt, ψ, g, b, n.toIsEigen, al⟩
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨M, d, m, ψ, g, hd, eχ, n.form, lt, rfl⟩

lemma tfae (F : IsEigen κ χ f b) : [IsNew κ χ f b, f ∉ Submodule.span ℂ (oldForms κ N),
    ∀ (M : ℕ) (ψ : DirichletCharacter ℂ M) g a, IsEigen κ ψ g a → Alike χ b ψ a → N ≤ M].TFAE := by
  rw [((hκ.level N χ F.pos).2.2 f F.form).2.2.2.1]
  tfae_have 1 → 2 := not_mem_old_of_isNew
  tfae_have 2 → 3 := fun o M ψ g a G al => by
    obtain ⟨x, c, e, ξ, n, al'⟩ := (split hm he hu F).resolve_right fun h => o h.1
    obtain ⟨M', ψ', g', b', e', ξ', m, -, n', al'', -⟩ := source hm he hu G
    exact (unique he hu n n' (alike_trans (alike_symm al') (alike_trans al al''))).1.trans_le (Nat.le_of_dvd G.pos m)
  tfae_have 3 → 1 := fun h => by
    obtain ⟨x, c, e, ξ, n, -⟩ := (split hm he hu F).resolve_right fun ⟨_, M, lt, ψ, g, a, G, al⟩ => lt.not_ge (h M ψ g a G al)
    have x0 : x ≠ 0 := left_ne_zero_of_smul n.ne
    exact ⟨F, by simpa only [inv_smul_smul₀ x0] using (new_smul n.toIsNew (inv_ne_zero x0)).new⟩
  tfae_finish

end GeneralLinearForms.ClassicalNewforms.Hecke

open GeneralLinearForms.ClassicalNewforms.Hecke in
theorem GeneralLinearForms.ClassicalNewforms.s_all (h1 : ∀ κ, St_space κ) (h3 : ∀ κ, St_four κ) (h4 : ∀ κ, FormSpaceCharacterization₂ κ) (h5 : ∀ κ, PeterssonInnerProductCore κ) (h6 : All St_level) (h7 : All St_main) (h11 : All St_eqn) (h12 : St_uniq) : St_all := by
  have : ∀ κ, H κ := fun κ => ⟨h1 κ, h3 κ, h4 κ, h5 κ, h6 κ⟩
  refine ⟨fun F => ?_, fun F => ?_, fun hN F => Submodule.span_mono ?_ (span_le hN ((form_iff hN).1 F)), fun F => ?_, unique (h11 _) h12, tfae (h7 _) (h11 _) h12⟩
  · obtain ⟨x, b, e, ξ, n, -⟩ := (split (h7 _) (h11 _) h12 F.toIsEigen).resolve_right fun h => not_mem_old_of_isNew F h.1
    exact ⟨x, b, e, ξ, n⟩
  · obtain ⟨⟨⟨D, h⟩, -⟩, c⟩ := h11 _ _ _ F.pos _ _ _ _ F
    exact ⟨fun p hp z hz => ((h ⟨p, hp⟩).2 z hz).2, c⟩
  · rintro _ ⟨M, d, m, ψ, g, hd, e, -, ⟨⟨a, n⟩, -⟩, rfl⟩
    exact ⟨M, d, m, ψ, g, a, hd, e, n, rfl⟩
  · obtain ⟨M, ψ, g, b, e, ξ, m, -, n, al, r⟩ := source (h7 _) (h11 _) h12 F
    exact ⟨M, ψ, g, b, e, ξ, n, al, m, r⟩
