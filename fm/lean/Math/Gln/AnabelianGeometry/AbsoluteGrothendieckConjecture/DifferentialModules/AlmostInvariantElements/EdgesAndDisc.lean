import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantElements.RationalApproximationKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantElements.IterateNorms

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent
noncomputable section

theorem inv_key2 {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ} (hp : p.Prime)
    (hpK : ‖(p : K)‖ ≤ (p : ℝ)⁻¹) (e : ℕ) {ε' : ℝ} (hε' : ∀ x : ℝ, x ^ p ^ e ≤ (p : ℝ)⁻¹ → x ≤ ε')
    {Ψ : Type} [NormedField Ψ] {L : Subfield K} {t0 : T1 K} {c : K} (hc : c ≠ 0)
    (hcL : c ∈ L) (hn : nT t0 = ‖c‖) (h0 : z0 K t0 = 0) (ι : T1 K →+* Ψ) (hι : ∀ t, ‖ι t‖ = nT t)
    {s : Set Ψ} (hs : ∀ y ∈ s, y = ι t0 ∨ ∃ l ∈ L, y = ι (cT K l)) {g : Ψ}
    (hg : g ∈ Subfield.closure s) {t : T1 K} (ht : ‖ι t‖ ≤ 1) (htg : ‖ι t ^ p ^ e - g‖ ≤ (p : ℝ)⁻¹) :
    (∃ l ∈ L, ‖z0 K t ^ p ^ e - l‖ ≤ (p : ℝ)⁻¹) ∧ ∀ (Ψ' : Type) [NormedField Ψ'] [IsUltrametricDist Ψ']
      (φ : T1 K →+* Ψ'), (∀ u, ‖φ u‖ ≤ nT u) → ‖φ t0‖ ≤ (p : ℝ)⁻¹ * ‖c‖ →
      ‖φ t - φ (cT K (z0 K t))‖ ≤ ε' := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [hι] at ht
  obtain ⟨h1, h2⟩ := inv_key hc hcL hn h0 ι hι hs hg (tateGaussNorm_pow_le_one ht (p ^ e)) (η := (p : ℝ)⁻¹)
    (by positivity) (inv_le_one_of_one_le₀ hp1) (by rw [map_pow]; exact htg)
  rw [map_pow] at h1
  refine ⟨h1, fun Ψ' _ _ φ hφ hφ0 => hε' _ ?_⟩
  have hp' : ‖(p : Ψ')‖ ≤ (p : ℝ)⁻¹ := by
    have := hφ (cT K (p : K))
    rw [tateNorm_const, map_natCast, map_natCast] at this
    exact this.trans hpK
  have h3 := h2 Ψ' φ hφ hφ0
  simp only [map_pow] at h3
  refine (inv_root hp hp' e ((hφ t).trans ht) ((hφ _).trans ?_)).trans (max_le le_rfl h3)
  rw [tateNorm_const]; exact (inv_z0_le t).trans ht

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  {μ0 : ℝ} {m k r : ℕ} {S : Con p CC μ0 m k r}

theorem inv_c4 (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) (W : Tw2 S) (hp : p.Prime)
    (hpC : ‖(p : CC)‖ = (p : ℝ)⁻¹) (e : ℕ) {ε' : ℝ} (hε' : ∀ x : ℝ, x ^ p ^ e ≤ (p : ℝ)⁻¹ → x ≤ ε')
    {a : Fin m → ℕ} {n1 : ℕ} (ha : ∀ i, a i ≤ n1) (z' : Ix m) (hz' : z'.a = ⊤) :
    ∃ ν : ℕ, ∀ (z : Ix m) (hz : z.a = ⊤) (hn : z'.n ≤ z.n) (f : T1 CC), ν ≤ z.n →
      inv_Low W.toTw0 a n1 (p ^ e) z (W.ψ z hz z hz le_rfl f) →
      ‖W.ψ z hz z' hz' hn f - algebraMap CC _ (z0 CC f)‖ ≤ ε' := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hη : 0 < (p : ℝ)⁻¹ * S.ρ 0 0 := mul_pos (inv_pos.2 hp0) (S.ρ_pos _ _)
  obtain ⟨b, hb⟩ := S.exists_pow_small₂ 0 _ hη
  refine ⟨n1 + z'.n + b, fun z hz hn f hν ⟨h1, h2, h3, g, hg, h4⟩ => ?_⟩
  have hal : ¬ dead z.a 0 := fun ⟨i, hi, _⟩ => (Fin.succ_ne_zero i) hi.symm
  obtain ⟨hcv, hnm⟩ := inv_Z_norm S hSb hIn ha z h1 h2 hal
  obtain ⟨t0, ht0, ht⟩ := W.ψ_lift z hz _ hcv
  obtain ⟨c, hc, hc1, hc2⟩ := inv_rad_c S n1 (fin a) 0
  have := (inv_key2 hp hpC.le e hε' (L := ⊤) (t0 := t0) hc trivial
    (by rw [← W.ψ_norm z hz, ht, (W.pl z).ev_norm _ hcv, hnm, hc1])
    (by rw [ht0, inv_Z_const S hSb hIn]) (W.ψ z hz z hz le_rfl) (W.ψ_norm z hz) (by
      rintro y (⟨c', rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨c', trivial, (W.psi_algebraMap₃ z hz z hz le_rfl c').symm⟩
      · left
        revert hj
        refine Fin.cases (fun _ => (ht z hz le_rfl).symm) (fun i hj => ?_) j
        exact absurd ⟨i, rfl, by rw [hz]; rfl⟩ hj) hg h3 h4).2 _ (W.ψ z hz z' hz' hn)
    (W.ψ_is z hz z' hz' hn).1 (by
      rw [ht]
      refine (inv_Z_small S hSb hIn (W.pl z') 0 _ hη.le fun _ => hb z'.n _ (by omega)).trans ?_
      exact mul_le_mul_of_nonneg_left hc2 (by positivity))
  rwa [W.psi_algebraMap₃] at this

theorem inv_top_eq {i : Fin m} {z z' : Ix m} (h : Adj i z z') (hi : z'.a i = ⊤) : z' = z.top i := by
  obtain ⟨n, a, ok⟩ := z'
  obtain ⟨h1, h2, -⟩ := h
  have : a = Function.update z.a i ⊤ := by
    funext j
    by_cases hj : j = i
    · subst hj; simpa using hi
    · rw [Function.update_of_ne hj]; exact h2 j hj
  change n = z.n at h1
  subst h1 this
  rfl

theorem inv_c3 (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) (W : Tw2 S) (hp : p.Prime)
    (hpC : ‖(p : CC)‖ = (p : ℝ)⁻¹) (e : ℕ) {ε' : ℝ} (hε' : ∀ x : ℝ, x ^ p ^ e ≤ (p : ℝ)⁻¹ → x ≤ ε')
    {a : Fin m → ℕ} {n1 : ℕ} (ha : ∀ i, a i ≤ n1) {b : ℕ}
    (hb : ∀ (i : Fin m) n t, n + b ≤ t → BoundedOnClosedDisc (S.ρ i.succ n)
      ((fun f => PowerSeries.subst (S.pp i.succ) f)^[t] PowerSeries.X) ((p : ℝ)⁻¹ * S.ρ i.succ 0))
    (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) (z' : Ix m) (h : Adj i z z') (f : T1 (W.fd (z.top i)).Ψ)
    (hz' : z'.a i = ⊤) (hL : inv_Low W.toTw0 a n1 (p ^ e) z (W.φ z i hi z (adj_refl i z) f)) :
    inv_Low W.toTw0 a n1 (p ^ e) z' (W.φ z i hi z' h f) ∧
      ∀ z'' (h'' : Adj i z z''), ((n1 + b : ℕ) : ℕ∞) ≤ z''.a i → ∀ c : CC,
        ‖W.φ z i hi z'' h'' f - algebraMap CC _ c‖ ≤ max ε' ‖W.φ z i hi z' h f - algebraMap CC _ c‖ := by
  obtain rfl := inv_top_eq h hz'
  obtain ⟨h1, h2, h3, g, hg, h4⟩ := hL
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hη : 0 < (p : ℝ)⁻¹ * S.ρ i.succ 0 := mul_pos (inv_pos.2 hp0) (S.ρ_pos _ _)
  have h2' : ∀ j, (z.top i).a j = a j ∨ (z.top i).a j = ⊤ := fun j => by
    by_cases hj : j = i
    · subst hj; exact Or.inr hz'
    · rw [h.2.1 j hj]; exact h2 j
  have hal : ¬ dead z.a i.succ := fun ⟨l, hl, hl'⟩ => hi (by rw [Fin.succ_injective _ hl]; exact hl')
  obtain ⟨hcv, hnm⟩ := inv_Z_norm S hSb hIn ha z h1 h2 hal
  obtain ⟨t0, ht⟩ := W.φ_lift z i hi _ hcv
  obtain ⟨c, hc, hc1, hc2⟩ := inv_rad_c S n1 (fin a) i.succ
  have hmem : ∀ c' : CC, algebraMap CC (W.fd (z.top i)).Ψ c' ∈ Subfield.closure (inv_gens W.toTw0 n1 (z.top i)) :=
    fun c' => Subfield.subset_closure (Or.inl ⟨c', rfl⟩)
  obtain ⟨k1, k2⟩ := inv_key2 (K := (W.fd (z.top i)).Ψ) hp
    (by rw [← map_natCast (algebraMap CC _), norm_algebraMap', hpC]) e hε'
    (t0 := t0) ((map_ne_zero (algebraMap CC _)).2 hc) (hmem c)
    (by rw [← W.φ_norm z i hi, ht, (W.pl z).ev_norm _ hcv, hnm, norm_algebraMap', hc1])
    (by rw [← W.φ_top z i hi h, ht]; exact inv_Z_zero S hSb hIn _ ⟨i, rfl, hz'⟩ _)
    (W.φ z i hi z (adj_refl i z)) (W.φ_norm z i hi) (by
      rintro y (⟨c', rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨_, hmem c', (W.phi_algebraMap₂ z i hi z _ c').symm⟩
      · by_cases hji : j = i.succ
        · subst hji; exact Or.inl (ht z _).symm
        · have hj' : ¬ dead (z.top i).a j := fun ⟨l, hl, hl'⟩ => hj ⟨l, hl, by
            rw [← h.2.1 l fun hli => hji (by rw [hl, hli])]; exact hl'⟩
          refine Or.inr ⟨_, Subfield.subset_closure (Or.inr ⟨j, hj', rfl⟩), ?_⟩
          rw [(W.φ_is z i hi z _).2.1 _ (inv_Z_norm S hSb hIn ha (z.top i) h1 h2' hj').1,
            kill_Z_eq_self S hSb hIn hj']
          rfl) hg h3 h4
  rw [W.φ_top]
  refine ⟨⟨h1, h2', (inv_z0_le f).trans ((W.φ_norm z i hi f).ge.trans h3), k1⟩, fun z'' h'' ha1 c' => ?_⟩
  have k3 := k2 _ (W.φ z i hi z'' h'') (W.φ_is z i hi z'' h'').1 (by
    rw [ht, norm_algebraMap']
    refine (inv_Z_small S hSb hIn (W.pl z'') i.succ _ hη.le fun hd => ?_).trans
      (mul_le_mul_of_nonneg_left hc2 (by positivity))
    have hne : z''.a i ≠ ⊤ := fun ht => hd ⟨i, rfl, ht⟩
    obtain ⟨w, hw⟩ := ENat.ne_top_iff_exists.1 hne
    have ok := (z''.ok i).resolve_left hne
    have hn := h''.1
    rw [← hw] at ok ha1
    have ok' : w ≤ z''.n := by exact_mod_cast ok
    have ha' : n1 + b ≤ w := by exact_mod_cast ha1
    change BoundedOnClosedDisc (S.ρ i.succ (z''.n - (z''.a i).toNat)) _ _
    rw [← hw, ENat.toNat_coe]
    exact hb i _ _ (by omega))
  have e1 : W.φ z i hi z'' h'' f - algebraMap CC _ c' =
      (W.φ z i hi z'' h'' f - W.φ z i hi z'' h'' (cT _ (z0 _ f))) +
        W.φ z i hi z'' h'' (cT _ (z0 _ f - algebraMap CC _ c')) := by
    rw [map_sub, map_sub, W.phi_algebraMap₂]; ring
  rw [e1]
  refine (inv_add_le _ _).trans (max_le_max k3 (((W.φ_is z i hi z'' h'').1 _).trans ?_))
  rw [tateNorm_const]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
