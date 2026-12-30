import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsMarks

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension Subgroup
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition)
section
variable {p : ℕ} [Fact p.Prime] {X Y Z : Type} [Group X] [TopologicalSpace X] [Pf X] [Group Y] [TopologicalSpace Y] [Pf Y] [Group Z] [TopologicalSpace Z] [Pf Z]
theorem xa_lift (f : X →ₜ* Z) (g : Y →ₜ* Z) (i : Function.Injective g) (h : ∀ x, ∃ y, g y = f x) : ∃ k : X →ₜ* Y, ∀ x, g (k x) = f x := by
  choose k hk using h
  exact ⟨⟨MonoidHom.mk' k fun a b => i (by simp [hk]), (g.continuous.isClosedEmbedding i).isInducing.continuous_iff.2 (f.continuous.congr fun x => (hk x).symm)⟩, hk⟩
theorem xa_desc (ρ : X →ₜ* Y) (f : X →ₜ* Z) (s : Function.Surjective ρ) (h : ∀ x, ρ x = 1 → f x = 1) : ∃ k : Y →ₜ* Z, ∀ x, k (ρ x) = f x := by
  have e : ∀ x, ρ.toMonoidHom.liftOfSurjective s ⟨f.toMonoidHom, h⟩ (ρ x) = f x := fun x => MonoidHom.liftOfRightInverse_comp_apply ρ.toMonoidHom _ _ _ x
  exact ⟨⟨_, (ρ.continuous.isClosedMap.isQuotientMap ρ.continuous s).continuous_iff.2 (f.continuous.congr fun x => (e x).symm)⟩, e⟩
theorem xa_nat (A : Multiplicative ℤ_[p] →ₜ* X) (s : ℤ_[p]) (n : ℕ) : A (ofAdd (s * n)) = A (ofAdd s) ^ n := by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
theorem xa_ext {A C : Multiplicative ℤ_[p] →ₜ* X} {g h : X} {s : ℤ_[p]} (e : g * A (ofAdd 1) * g⁻¹ = h * C (ofAdd s) * h⁻¹) (t : ℤ_[p]) : g * A (ofAdd t) * g⁻¹ = h * C (ofAdd (s * t)) * h⁻¹ :=
  PadicInt.denseRange_natCast.induction_on t (isClosed_eq (by fun_prop) (by fun_prop)) fun n => by rw [xa_nat, ← conj_pow, ← e, conj_pow, ← xa_nat, one_mul]
theorem xa_mem {A : Multiplicative ℤ_[p] →ₜ* X} {H : Subgroup X} (c : IsClosed (H : Set X)) {s t : ℤ_[p]} (h : A (ofAdd s) ∈ H) (d : s ∣ t) : A (ofAdd t) ∈ H := by
  obtain ⟨t, rfl⟩ := d
  exact PadicInt.denseRange_natCast.induction_on (p := fun t => A (ofAdd (s * t)) ∈ H) t (c.preimage (by fun_prop)) fun n => xa_nat A s n ▸ pow_mem h n
theorem xa_le {S : Set X} (f : X →ₜ* Y) (H : Subgroup Y) [H.Normal] (c : IsClosed (H : Set Y)) (h : ∀ x ∈ S, f x ∈ H) : ∀ x ∈ _root_.closure (normalClosure S : Set X), f x ∈ H :=
  closure_minimal (normalClosure_le_normal (N := H.comap f.toMonoidHom) h) (c.preimage f.continuous)
theorem notVirtuallyCommutative_of_surjective (f : X →ₜ* Y) (s : Function.Surjective f) (h : NotVirtuallyCommutative Y) : NotVirtuallyCommutative X := fun U => by
  obtain ⟨_, ⟨x, a, rfl⟩, _, ⟨y, b, rfl⟩, n⟩ := h ⟨U.toSubgroup.map f.toMonoidHom, f.toMonoidHom.isOpenMap_of_sigmaCompact s f.continuous _ U.isOpen⟩
  exact ⟨x, a, y, b, fun c => n (c.map _)⟩
variable {g h n k : ℕ}
theorem xa_mark {χ : X →* ℤ_[p]ˣ} (N : Mx χ g n Y Z) (e : Z) (i : Fin n) : ∃ i' y, ∀ t, e * N.j (N.S.c i (ofAdd t)) * e⁻¹ = N.j (y * N.S.c i' (ofAdd (χ (N.π e) * t)) * y⁻¹) := by
  choose σ hσ using fun q => (N.ex (e * N.j q * e⁻¹)).1 (by simp [(N.ex _).2 ⟨q, rfl⟩])
  obtain ⟨i', c⟩ := (N.mark e σ hσ).1 i
  obtain ⟨y, c⟩ := isConj_iff.1 c
  refine ⟨i', y, fun t => ?_⟩
  rw [map_mul, map_mul, map_inv]
  exact xa_ext (A := N.j.comp (N.S.c i)) (C := N.j.comp (N.S.c i')) ((hσ _).symm.trans ((congrArg N.j c.symm).trans (by rw [map_mul, map_mul, map_inv]; rfl))) t
theorem xa_ker (sh : ProPSurfaceSubgroupLemma) {S : ProPSurfaceGroup p g n Y} {T : ProPSurfaceGroup p h k X} {V : Subgroup Y} {c q e} (h2 : 2 < 2 * g + n) (h0 : 0 < n) (o : IsOpen (V : Set Y)) (cs : IsOpenSubgroupCusps S V c q e) (ψ : X →ₜ* Y) (r : ∀ v ∈ V, ∃ x, ψ x = v)
    (hc : ∀ b, ∃ v ∈ V, ∀ t, ψ (T.c b (ofAdd t)) = v * q b * S.c (c b) (ofAdd (p ^ e b * t)) * (v * q b)⁻¹) (a : Fin n → ℤ_[p]) (d : Fin k → ℤ_[p]) (ha : ∀ b, Associated (p ^ e b * d b) (a (c b))) (y : Y) :
    y ∈ _root_.closure (normalClosure (Set.range fun i => S.c i (ofAdd (a i))) : Set Y) ↔ ∃ x ∈ _root_.closure (normalClosure (Set.range fun b => T.c b (ofAdd (d b))) : Set X), ψ x = y := by
  constructor
  · let K := (normalClosure (Set.range fun b => T.c b (ofAdd (d b)))).topologicalClosure
    have nK : K.Normal := is_normal_topologicalClosure _
    refine fun m => closure_minimal (t := K.map ψ.toMonoidHom) (fun y m => ?_) (((isClosed_topologicalClosure _).isCompact.image ψ.continuous).isClosed) m
    obtain ⟨v, m1, rfl⟩ := ((sh p g n Y S V h2 h0 o).2 k c q e cs).2 a (fun b => (Dvd.intro _ rfl).trans (ha b).dvd) y m
    have : ((K.map ψ.toMonoidHom).comap V.subtype).Normal := ⟨by
      rintro x ⟨z, m, e⟩ u
      obtain ⟨w, hw⟩ := r u u.2
      exact ⟨_, nK.conj_mem z m w, by simpa [hw] using e⟩⟩
    refine normalClosure_le_normal (N := (K.map ψ.toMonoidHom).comap V.subtype) ?_ m1
    rintro x ⟨b, e⟩
    obtain ⟨v, m, hv⟩ := hc b
    obtain ⟨w, rfl⟩ := r v m
    obtain ⟨u, hu⟩ := ha b
    refine ⟨_, nK.conj_mem' _ (xa_mem (isClosed_topologicalClosure _) (le_topologicalClosure _ (subset_normalClosure ⟨b, rfl⟩)) (Dvd.intro (u : ℤ_[p]) rfl)) w, ?_⟩
    show ψ _ = x.1
    rw [map_mul, map_mul, map_inv, hv, ← mul_assoc (_ : ℤ_[p]), hu, e]; group
  · rintro ⟨x, m, rfl⟩
    have := is_normal_topologicalClosure (normalClosure (Set.range fun i => S.c i (ofAdd (a i))))
    refine xa_le ψ (topologicalClosure _) (isClosed_topologicalClosure _) ?_ x m
    rintro _ ⟨b, rfl⟩
    obtain ⟨v, -, hv⟩ := hc b
    rw [hv]
    exact this.conj_mem _ (xa_mem (isClosed_topologicalClosure _) (le_topologicalClosure _ (subset_normalClosure ⟨c b, rfl⟩)) (ha b).symm.dvd) _
end
section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {B D E : Type} [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E] {χ : B →* ℤ_[p]ˣ} {j : D →ₜ* E} {π : E →ₜ* B}
  {m : Fin n → Multiplicative ℤ_[p] →ₜ* D} {L : Lo p n} {f : L.E →ₜ* E} {φ : L.P →ₜ* D}
theorem padicHom_unit_ne_one {A : Multiplicative ℤ_[p] →ₜ* D} {u : ℤ_[p]} (h : IsUnit u) (n : A (ofAdd 1) ≠ 1) : A (ofAdd u) ≠ 1 := fun e => n (xa_mem (H := ⊥) isClosed_singleton e h.dvd)
theorem xa_mk (hm : ∀ i, ∃ u : ℤ_[p]ˣ, IsConj (m i (ofAdd (u : ℤ_[p]))) (φ (L.N.S.c i (ofAdd 1)))) (i) : ∃ (u : ℤ_[p]ˣ) (x : D), ∀ t, φ (L.N.S.c i (ofAdd t)) = x * m i (ofAdd (u * t)) * x⁻¹ := by
  obtain ⟨u, c⟩ := hm i
  obtain ⟨x, c⟩ := isConj_iff.1 c
  exact ⟨u, x, fun t => by simpa using xa_ext (A := φ.comp (L.N.S.c i)) (g := 1) (by simpa using c.symm) t⟩
theorem xa_same (ob : IsMarkedOrbifoldExtension χ j π m) (td : TorsionInMalnormalMarks m) (fj : ∀ q, f (L.N.j q) = j (φ q)) (hm : ∀ i, ∃ u : ℤ_[p]ˣ, IsConj (m i (ofAdd (u : ℤ_[p]))) (φ (L.N.S.c i (ofAdd 1)))) (e : L.E) (i) :
    ∃ i' y, (∀ t, e * L.N.j (L.N.S.c i (ofAdd t)) * e⁻¹ = L.N.j (y * L.N.S.c i' (ofAdd (L.χ (L.N.π e) * t)) * y⁻¹)) ∧ (m i (ofAdd 1) ≠ 1 ∨ m i' (ofAdd 1) ≠ 1 → i = i') := by
  obtain ⟨i', y, h⟩ := xa_mark L.N e i
  refine ⟨i', y, h, fun n => ?_⟩
  obtain ⟨u, x, a⟩ := xa_mk hm i
  obtain ⟨u', x', a'⟩ := xa_mk hm i'
  obtain ⟨q, b⟩ := ob.2.2.2 (f e * j x) i
  rw [map_mul j, map_mul j, map_inv j] at b
  have b := xa_ext (A := j.comp (m i)) (C := j.comp (m i)) b (u * 1)
  have c := congrArg f (h 1)
  rw [map_mul, map_mul, map_inv, fj, fj, map_mul φ, map_mul φ, map_inv φ, a, a'] at c
  have d : (φ y * x')⁻¹ * q * m i (ofAdd (χ (π (f e * j x)) * (u * 1))) * ((φ y * x')⁻¹ * q)⁻¹ = m i' (ofAdd (u' * (L.χ (L.N.π e) * 1))) := ob.1 (by
    simp only [map_mul j, map_inv j] at c ⊢
    calc _ = (j (φ y) * j x')⁻¹ * (j q * (j.comp (m i)) _ * (j q)⁻¹) * (j (φ y) * j x') := by simp only [mul_assoc, mul_inv_rev, inv_inv]; rfl
      _ = (j (φ y) * j x')⁻¹ * (f e * (j x * j (m i (ofAdd (u * 1))) * (j x)⁻¹) * (f e)⁻¹) * (j (φ y) * j x') := by rw [← b]; simp only [mul_assoc, mul_inv_rev]; rfl
      _ = _ := by rw [c]; group)
  refine (td.2 _ _ _ _ _ d (n.elim (fun n => ?_) (padicHom_unit_ne_one (by simp)))).1
  rw [← d, Ne, conj_eq_one_iff]
  exact padicHom_unit_ne_one (by simp) n
end
end ProPGrothendieck.OrbifoldSurfaceGroup
