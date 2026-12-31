import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
theorem o1_cen {H : Type} [Group H] {r s c : H} (h : s * r = r * s * c) (hc : ∀ x, c * x = x * c) (n : ℕ) :
    s ^ n * r = r * s ^ n * c ^ n ∧ ∃ k : ℕ, (r * s) ^ n = r ^ n * s ^ n * c ^ k := by
  have hk : ∀ (k : ℕ) x, c ^ k * x = x * c ^ k := fun k x => (Commute.pow_left (hc x) k).eq
  induction n with
  | zero => exact ⟨by simp, 0, by simp⟩
  | succ n ih =>
    obtain ⟨a, k, b⟩ := ih
    refine ⟨?_, n + k, ?_⟩
    · calc s ^ (n + 1) * r = s * (s ^ n * r) := by rw [pow_succ', mul_assoc]
        _ = s * r * s ^ n * c ^ n := by rw [a]; simp only [mul_assoc]
        _ = r * s * (c * s ^ n) * c ^ n := by rw [h]; simp only [mul_assoc]
        _ = _ := by rw [hc, pow_succ', pow_succ']; simp only [mul_assoc]
    · calc (r * s) ^ (n + 1) = r ^ n * (s ^ n * r) * s * c ^ k := by rw [pow_succ, b, mul_assoc, hk]; simp only [mul_assoc]
        _ = r ^ n * r * s ^ n * (c ^ n * s) * c ^ k := by rw [a]; simp only [mul_assoc]
        _ = _ := by rw [hk, pow_succ, pow_succ, pow_add]; simp only [mul_assoc]
theorem o1_holds : O1 := by
  intro p N A _ _ R T f _ hf hR
  let K := f.ker.map T.subtype
  have mK : ∀ t : T, t.1 ∈ K ↔ f t = 1 := fun t => ⟨fun ⟨u, h, e⟩ => (Subtype.ext e : u = t) ▸ h, fun h => ⟨t, h, rfl⟩⟩
  have : K.Normal := ⟨by
    rintro _ ⟨t, h, rfl⟩ n
    obtain ⟨u, e, v⟩ := hf n t
    exact ⟨u, v.trans h, e⟩⟩
  let q := QuotientGroup.mk' K
  have eq : ∀ t u : T, q t = q u ↔ f t = f u := fun t u => by
    rw [show q t = q u ↔ (t⁻¹ * u : T).1 ∈ K from QuotientGroup.eq, mK, map_mul, map_inv, inv_mul_eq_one]
  have cen : ∀ t ∈ T, ∀ x, q t * x = x * q t := fun t h x => by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective K x
    obtain ⟨u, e, v⟩ := hf n ⟨t, h⟩
    have := (eq _ _).2 v
    rw [e, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at this
    exact this.symm
  refine ⟨MonoidHom.mk' (fun r => f ⟨r.1 ^ p, (hR r r.2).1⟩ ^ p) fun r s => ?_, fun r t e => by
    simp only [MonoidHom.mk'_apply]; congr 2; exact Subtype.ext e.symm⟩
  have hc := (hR _ (inv_mem s.2)).2 _ (inv_mem r.2)
  obtain ⟨a, k, b⟩ := o1_cen (r := q r) (s := q s) (by simp [mul_assoc]) (cen _ hc) p
  rw [← map_pow, cen _ (hR s s.2).1, left_eq_mul] at a
  have a' := (eq (⟨_, hc⟩ ^ p) 1).1 (by simpa using a)
  have b' := (eq ⟨(r * s).1 ^ p, (hR _ (r * s).2).1⟩ (⟨r.1 ^ p, (hR r r.2).1⟩ * ⟨s.1 ^ p, (hR s s.2).1⟩ * ⟨_, hc⟩ ^ k)).1 (by simpa using b)
  rw [b', map_mul, map_mul, mul_pow, mul_pow, map_pow, ← pow_mul, mul_comm k, pow_mul, ← map_pow f ⟨_, hc⟩ p, a']
  simp
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
