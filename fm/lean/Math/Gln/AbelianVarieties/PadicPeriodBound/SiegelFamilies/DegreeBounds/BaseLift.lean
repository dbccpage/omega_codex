import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.DegreeOnePlace

open Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T
theorem loc_hom {P F S E : Type} [CommRing P] [CommRing F] [CommRing S] [CommRing E] (ψ : P →+* F) (φ : P →+* E) (d : P) (s : E) (hd : s * φ d = 1)
    (h : ∀ B, ψ B = 0 → φ B = 0) (ι : S →+* F) (hS : ∀ f, ι f ∈ K.locS ψ d) :
    ∃ χ : S →+* E, ∀ f k B, ψ d ^ k * ι f = ψ B → χ f = s ^ k * φ B := by
  choose m B e using hS
  have key : ∀ f (k : ℕ) D, ψ d ^ k * ι f = ψ D → s ^ m f * φ (B f) = s ^ k * φ D := fun f k D hD => by
    have := h (B f * d ^ k - D * d ^ m f) (by simp only [map_sub, map_mul, map_pow, ← hD, ← e]; ring)
    simp only [map_sub, map_mul, map_pow] at this
    have h1 : ∀ k, s ^ k * φ d ^ k = 1 := fun k => by rw [← mul_pow, hd, one_pow]
    linear_combination s ^ m f * s ^ k * this - s ^ m f * φ (B f) * h1 k + s ^ k * φ D * h1 (m f)
  refine ⟨RingHom.mk' ⟨⟨fun f => s ^ m f * φ (B f), ?_⟩, fun f g => ?_⟩ fun f g => ?_, key⟩
  · simpa using key 1 0 1 (by simp)
  · refine (key _ (m f + m g) (B f * B g) (by rw [map_mul, map_mul, ← e, ← e]; ring)).trans ?_
    rw [map_mul, pow_add, mul_mul_mul_comm]
  · refine (key _ (m f + m g) (d ^ m g * B f + d ^ m f * B g) (by simp only [map_add, map_mul, map_pow, ← e]; ring)).trans ?_
    rw [map_add, mul_add, ← key f (m f + m g) (d ^ m g * B f) (by rw [map_mul, map_pow, ← e]; ring), 
      ← key g (m f + m g) (d ^ m f * B g) (by rw [map_mul, map_pow, ← e]; ring)]
    rfl

variable {K₀ : IntermediateField ℚ ℂ} {n g l M : ℕ} {Φ : Raw K₀ n g} {A : Subring (Tot Φ Φ.T → ℂ)} {X : Dat A n g Φ.ι} {a : Bool → A} {O : Set A}
def up (Φ : Raw K₀ n g) : (MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b))[X] →+* (MP (Fin n) K₀)[X] := mapRingHom (MvPolynomial.map (K.ringHomToField K₀ Φ.b))
def pk {E : Type} [CommRing E] (k : K₀ →+* E) (y : Fin n → E) (t : E) : (MP (Fin n) K₀)[X] →+* E := eval₂RingHom (MvPolynomial.eval₂Hom k y) t
theorem eval_base_lift_eq {E : Type} [CommRing E] (k : K₀ →+* E) (y : Fin n → E) (x : Bool → E) (B) :
    MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (k.comp (K.ringHomToField K₀ Φ.b)) y) x (aeval (MvPolynomial.X true) B) = pk k y (x true) (up Φ B) := by
  rw [aeval_def, hom_eval₂, pk, up, coe_eval₂RingHom, coe_mapRingHom, eval₂_map, MvPolynomial.eval₂Hom_X']
  congr 1
  exact RingHom.ext fun p => (MvPolynomial.eval₂Hom_C _ _ _).trans (MvPolynomial.eval₂_map _ _ _ _).symm
theorem up_d : up Φ (C Φ.d) = C (K.dK Φ) := map_C _

theorem sig [FiniteDimensional ℚ K₀] (hF : Φ.Fam l) {R} (hR : LeastEquationCondition X R) (m : ℕ) : ∃ D, ∀ q [Fact q.Prime] (j : ℂ →+* ℂ_[q]) (Λ : Type) [CommRing Λ]
    (ρ : X.L →+* Λ) (Y : Amb q n g Φ.ι) π (e : Λ ≃+* Y.X.L) k (h : Pl M a O j ρ π e k), D ≤ q → ∃ σ : X.L →+* Y.A, (∀ x, σ x ∈ Y.X.L ∧ ‖σ x - π x ^ q‖ ≤ qi q) ∧
    (∀ N x, (q : Λ) ^ N ∣ ρ x → ‖σ x‖ ≤ qi q ^ N) ∧ (∀ t, σ ⟨_, h.md.fx.γL t⟩ ∈ (h.vr.lv m ∅).S (D * q)) ∧
    ∀ ν, σ ⟨_, h.md.fx.γL (.inl ν)⟩ = Y.X.y ν ^ q := by
  obtain ⟨G, u, w, -, bz, rt⟩ := hF.etale
  have g0 : pp Φ (up Φ G) = 0 := funext fun z => (K.eval_map_ringHomToField _ _ _).trans (rt _ z.2.1)
  obtain ⟨H, hH⟩ := (hR.1 _).1 g0
  obtain ⟨N, N0, β, hβ⟩ := (K.poly_mem (RingHom.id _) (P.subringLocalizationNat (up Φ).range (nonZeroDivisors ℕ)) (fun c => by
      obtain ⟨r, r1, r2⟩ := den Φ.b c.2
      refine ⟨r, r1, C (MvPolynomial.C ⟨_, r2⟩), ?_⟩
      rw [up, coe_mapRingHom, map_C, MvPolynomial.map_C, show K.ringHomToField K₀ Φ.b ⟨_, r2⟩ = r * c from Subtype.ext (by simp [K.ringHomToField])]
      simp) fun i => P.le_subringLocalizationNat _ _ ⟨C (MvPolynomial.X i), by simp [up]⟩).2 (P.le_subringLocalizationNat _ _ ⟨Polynomial.X, by simp [up]⟩) (up Φ w * derivative R * H)
  replace hβ : up Φ β = N * (up Φ w * derivative R * H) := hβ
  have b1 : pp Φ (up Φ β) = N * pp Φ (C (K.dK Φ)) := by
    have : up Φ (derivative G) = derivative (R * H) := hH ▸ (derivative_map _ _).symm
    rw [hβ, ← up_d, ← bz]
    simp only [map_mul, map_add, map_natCast, this, g0, derivative_mul, (hR.1 R).2 dvd_rfl]
    ring
  obtain ⟨D, hD⟩ := newton_exists_root_of_bounded_degree (newton_standardEtaleIdeal bz) (Γ := Set.range MvPolynomial.X) (U := Set.range MvPolynomial.C) (mp_top _
    (fun r => Subring.subset_closure (.inl ⟨r, rfl⟩)) fun i => Subring.subset_closure (.inr ⟨i, rfl⟩)) m
  refine ⟨N + D + 1, fun q _ j Λ _ ρ Y π e k h hq => ?_⟩
  have ok := h.hat.ok
  have o := ok.odd.2.1
  have nb := fun c : IntegersAwayFrom₂ K₀ Φ.b => padic_norm_le_one_of_mem_localizedIntegers j h.nd.2 c.2
  have p0 : ∀ B (x : A), x.1 = pp Φ (up Φ B) → π x = pk k Y.X.y (π (a true)) (up Φ B) := fun B x hx => by
    obtain ⟨x', e⟩ := (K.poly_mem (((pp Φ).prod (pk k Y.X.y (π (a true)))).comp (up Φ)) (A.subtype.prod π).range (fun c => by
      obtain ⟨s, s1, s2⟩ := h.md.o2 c c.2
      exact ⟨s, Prod.ext (by simpa [up, eval_C_C_eq_const, K.ringHomToField] using s2) (by simpa [up, pk] using h.pc (h.md.fx.cO s1) (c := K.ringHomToField _ _ c) s2 (nb c))⟩)
      fun i => ⟨X.y i, Prod.ext (by simpa [up] using h.md.y i) (by simpa [up, pk] using h.py i)⟩).2
      ⟨a true, Prod.ext (by simpa [up] using h.md.t) (by simp [up, pk])⟩ B
    exact (Subtype.ext ((congrArg Prod.fst e).trans hx.symm) : x' = x) ▸ congrArg Prod.snd e
  obtain ⟨xd, d1⟩ := (K.poly_mem ((pp Φ).comp (up Φ)) A.subtype.range (fun c => by
      obtain ⟨s, -, s2⟩ := h.md.o2 c c.2
      exact ⟨s, by simpa [up, eval_C_C_eq_const, K.ringHomToField] using s2⟩) fun i => ⟨X.y i, by simpa [up] using h.md.y i⟩).1 Φ.d
  replace d1 : xd.1 = pp Φ (up Φ (C Φ.d)) := d1
  have d2 : π (a false) * π xd = 1 := by
    rw [← map_mul, ← map_one π, mul_comm]
    exact congrArg π (Subtype.ext (Eq.trans (by rw [← up_d, ← d1]; rfl) h.md.f))
  have kL : ∀ c : IntegersAwayFrom₂ K₀ Φ.b, k (K.ringHomToField _ _ c) ∈ Y.X.L := fun c => by
    obtain ⟨s, s1, s2⟩ := h.md.o2 c c.2
    exact h.pc (h.md.fx.cO s1) (c := K.ringHomToField _ _ c) s2 (nb c) ▸ h.vr.L _ (h.md.fx.cO s1)
  have kf : ∀ c : K₀, ‖j c‖ ≤ 1 → ‖k c - k c ^ q‖ ≤ qi q := fun c b => by
    obtain ⟨r, hr⟩ := h.ap c b 1
    exact (fr_int o ok.odd.1 (hr.trans_eq (pow_one _))).2
  have yL := fun i => (ok.rules.1.base.2 i).2.2.1
  have lq : ∀ t, π (Sum.elim X.y a t) ^ q ∈ (h.vr.lv m ∅).S q := fun t => by simpa using Lev.pow (CompletionMapConditions.ofγ (h := h.vr) t) q
  have lC : ∀ y x, MvPolynomial.eval₂Hom (k.comp (K.ringHomToField K₀ Φ.b)) y Φ.d = pk k y x (up Φ (C Φ.d)) := fun y x => by
    simpa using eval_base_lift_eq k y (fun _ => x) (C Φ.d)
  obtain ⟨x, x1, x2, x3⟩ := hD q Y.A (h.vr.lv m ∅) Y.X.L (MvPolynomial.eval₂Hom (k.comp (K.ringHomToField K₀ Φ.b)) fun i => Y.X.y i ^ q)
    (MvPolynomial.eval₂Hom (k.comp (K.ringHomToField K₀ Φ.b)) Y.X.y) (π ∘ a) q ok.odd.1 le_rfl ok.sat.1.1 ok.sat.1.2.1
    (fun r => ⟨mp_top (Y.X.L.comap _) (fun c => by simpa using kL c) (fun i => by simpa using pow_mem (yL i) q) r,
      mp_top _ (fun c => by simpa [frS] using And.intro (ynL ok (kL c)) (kf _ (nb c)))
        (fun i => by simpa [frS] using And.intro (ynL ok (pow_mem (yL i) q)) (ynL ok (yL i))) r⟩)
    (by rintro _ ⟨i, rfl⟩; simpa [h.py] using lq (.inl i))
    (by
      rintro _ ⟨c, rfl⟩
      obtain ⟨r, hr⟩ := h.ap (K.ringHomToField _ _ c) (nb c) m
      rw [MvPolynomial.eval₂Hom_C]
      exact Lev.near (Lev.int r) hr)
    (fun i => ⟨h.vr.L _ (h.md.fx.γL (.inr i)), lq (.inr i)⟩) fun f hf => RingHom.mem_ker.1 (Ideal.span_le.2 (by
      rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, RingHom.mem_ker]
      · rw [eval_base_lift_eq]; exact (p0 G 0 g0.symm).symm.trans (map_zero π)
      · rw [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, lC _ (π (a true)), ← p0 _ _ d1]
        exact sub_eq_zero.2 d2) hf)
  have e1 := x2 _ (Ideal.subset_span (.inl rfl))
  have e2 := x2 _ (Ideal.subset_span (.inr rfl))
  have e3 := (x3 (aeval (MvPolynomial.X true) β)).2.2
  rw [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, lC _ (x true), up_d, sub_eq_zero] at e2
  rw [eval_base_lift_eq, hH, map_mul] at e1
  rw [eval_base_lift_eq, eval_base_lift_eq, Function.comp_apply, ← p0 β (N * xd) (by rw [b1, ← up_d, ← d1]; rfl), hβ, map_mul, map_mul, map_mul π, map_natCast π] at e3
  obtain ⟨n1, r, n2⟩ := LevelElementCondition₂.nat ok 1 (cop (nonZeroDivisors.ne_zero N0) (by omega))
  obtain ⟨v, v1, v2⟩ := LevelRing.M.unit_near o.le o.le (mul_one 1) (n2.trans_lt ((pow_one _).trans_lt qi1))
  obtain ⟨v', -, v3⟩ := LevelRing.M.unit_near o.le (pow_mem (S := ub o) (nml (nml v1 (completed_norm_intCast_le_one ok r)) (h.vr.nπ (a false))) q)
    (by rw [← mul_pow, mul_mul_mul_comm, d2, mul_assoc v, v2, mul_one, one_pow]) (e3.trans_lt qi1)
  obtain ⟨σ, hσ⟩ := loc_hom (pp Φ) (pk k (fun i => Y.X.y i ^ q) (x true)) _ _ e2 (fun B b => by
    obtain ⟨B, rfl⟩ := (hR.1 B).1 b
    rw [map_mul, ← mul_one (_ * _), ← v3]
    linear_combination (exp := 1) (pk k (fun i => Y.X.y i ^ q) (x true) B * v' * pk k (fun i => Y.X.y i ^ q) (x true) N *
      pk k (fun i => Y.X.y i ^ q) (x true) (up Φ w * derivative R)) * e1) (A.subtype.comp X.L.subtype) fun f => h.md.loc f.2
  have s1 : ∀ (z : X.L) (c : K₀), (z.1.1 = fun _ => c.1) → σ z = k c := fun z c b => by
    exact (hσ z 0 (C (MvPolynomial.C c)) (by rw [pow_zero, one_mul, eval_C_C_eq_const]; exact b)).trans (by simp [pk])
  have s2 : ∀ ν, σ ⟨_, h.md.fx.γL (.inl ν)⟩ = Y.X.y ν ^ q := fun ν => by
    exact (hσ ⟨_, h.md.fx.γL (.inl ν)⟩ 0 _ (by rw [pow_zero, one_mul]; exact h.md.y ν)).trans (by simp [pk])
  have s3 : ∀ b, σ ⟨_, h.md.fx.γL (.inr b)⟩ = x b := by
    rintro (_ | _)
    · exact (hσ ⟨_, h.md.fx.γL (.inr false)⟩ 1 1 (by rw [pow_one, map_one]; exact h.md.f)).trans (by simp [pk])
    · exact (hσ ⟨_, h.md.fx.γL (.inr true)⟩ 0 _ (by rw [pow_zero, one_mul]; exact h.md.t)).trans (by simp [pk])
  have s4 : ∀ z, z ∈ Y.X.L.comap σ ⊓ frS σ (π.comp X.L.subtype) o ok.odd.1 := fun z => Subring.closure_le.2 (by
    have : ∀ (z : X.L) y, σ z = y → y ∈ Y.X.L → ‖y - π z ^ q‖ ≤ qi q → z ∈ Y.X.L.comap σ ⊓ frS σ (π.comp X.L.subtype) o ok.odd.1 := by
      rintro z _ rfl b c
      exact ⟨b, ynL ok b, h.vr.nπ _, c⟩
    rintro ⟨z, hz⟩ (b | ⟨i | i, rfl⟩)
    · obtain ⟨c, c1, c2, c3⟩ := h.po b
      exact this _ _ (s1 _ c c1) (c3 ▸ h.vr.L _ hz) ((show π z = k c from c3) ▸ kf c c2)
    · exact this _ _ (s2 i) (pow_mem (yL i) q) (by simp [h.py])
    · exact this _ _ (s3 i) (x1 i).1 (by simpa using (x3 (MvPolynomial.X i)).2.2)) (h.md.fx.top z)
  refine ⟨σ, fun z => ⟨(s4 z).1, (s4 z).2.2.2⟩, fun N' z b => ?_, ?_, s2⟩
  · refine Submodule.span_induction (p := fun (z : X.L) _ => ‖σ z‖ ≤ qi q ^ N') (fun z hz => ?_) (by simp) (fun _ _ _ _ b c => ?_) (fun c _ _ b => ?_) (((h.I N').2 z).1 b)
    · obtain ⟨c, c1, c2⟩ := hz
      rw [s1 z ⟨c, hR.2 _ z.2 c c2⟩ c2, h.nk, inv_pow]; exact c1
    · rw [map_add]; exact ultrametric_norm_add_le₁₁ b c
    · rw [smul_eq_mul, map_mul]; exact nml (s4 c).2.1 b
  · rintro (i | i)
    · rw [s2, ← h.py]; exact Lev.up (lq (.inl i)) (Nat.le_mul_of_pos_left _ (by omega))
    · rw [s3]; exact Lev.up (x1 i).2 (Nat.mul_le_mul_right _ (by omega))

end MumfordTateTateForms.LG.LevelRing.T
