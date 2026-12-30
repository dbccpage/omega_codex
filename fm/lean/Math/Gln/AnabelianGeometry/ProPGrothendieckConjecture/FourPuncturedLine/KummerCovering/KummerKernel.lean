import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.KummerCovering.CharactersAtCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.KummerCovering.CoveringAction

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.K
open Multiplicative IntermediateField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.AbsoluteGenusZero.N
theorem eq_one_iff_of_cusp_values {p : ℕ} [Fact p.Prime] {Q A B : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) [CommGroup A] [Field B] {K : Q →* A} {ψ : Q →* B} {ζ : A} {θ : B} {N β : ℕ} (n : N ≠ 0)
    (z : IsPrimitiveRoot ζ N) (t : IsPrimitiveRoot θ N) (c : IsLocallyConstant K) (d : IsLocallyConstant ψ) (a3 : K (S.c 3 (ofAdd 1)) = ζ) (a1 : K (S.c 1 (ofAdd 1)) = ζ⁻¹) (a0 : K (S.c 0 (ofAdd 1)) = ζ ^ β)
    (b3 : ψ (S.c 3 (ofAdd 1)) = θ) (b1 : ψ (S.c 1 (ofAdd 1)) = θ⁻¹) (b0 : ψ (S.c 0 (ofAdd 1)) = θ ^ β) (q : Q) : K q = 1 ↔ ψ q = 1 := by
  let H : Subgroup Q :=
    { carrier := {q | ∃ n : ℤ, K q = ζ ^ n ∧ ψ q = θ ^ n}
      mul_mem' := fun ⟨i, a, b⟩ ⟨j, a', b'⟩ => ⟨i + j, by rw [map_mul, a, a', zpow_add], by rw [map_mul, b, b', zpow_add₀ (t.ne_zero n)]⟩
      one_mem' := ⟨0, by simp⟩
      inv_mem' := fun ⟨i, a, b⟩ => ⟨-i, by rw [map_inv, a, zpow_neg], by rw [map_inv, b, zpow_neg]⟩ }
  obtain ⟨i, a, b⟩ := p0_dn S H (H.isClosed_of_isOpen (c.prodMk d {w | ∃ n : ℤ, w.1 = ζ ^ n ∧ w.2 = θ ^ n})) ⟨β, by simp [a0, b0]⟩ ⟨-1, by simp [a1, b1]⟩ ⟨1, by simp [a3, b3]⟩ q
  rw [a, b, z.zpow_eq_one_iff_dvd, t.zpow_eq_one_iff_dvd]
theorem kgH.inv {p : ℕ} [Fact p.Prime] {k F Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] [Group Q] [TopologicalSpace Q] [Pf Q] {S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q} {u : F} {x : k}
    {h : Ge k⟮u⟯ →* Q} (H : kgH S x h) {N β c : ℕ} (n : N ≠ 0) (hc : (β + 1) * (N + 1) = c + c) {ζ : k} (z : IsPrimitiveRoot ζ N) {y : F} (e : x ^ c • y ^ N * (u - 1) = u ^ β * (u - algebraMap k F x))
    {d : Ge k⟮u⟯} (o : d.1 y = ζ • y) : ∃ i : ConstantPreservingAutomorphisms k F, i.1.2 = 1 ∧ i.1.1 u = algebraMap k F x / u ∧ x ^ (β + 1) • i.1.1 y * y = 1 := by
  have m := mem_adjoin_simple_self k (algebraMap k F x / u)
  have t := H.tr (mem_adjoin_simple_self k u)
  have x0 : algebraMap k F x ≠ 0 := by simpa using H.x0
  have u0 : u ≠ 0 := G.cuspCoordinate_ne_zero (x := x) t 0
  have u1 : u - 1 ≠ 0 := G.cuspCoordinate_ne_zero (x := x) t 1
  have u3 : u - algebraMap k F x ≠ 0 := G.cuspCoordinate_ne_zero (x := x) t 3
  obtain ⟨g, g1, g2⟩ := exists_ringEquiv_map_transcendental H.d t (H.tr (w := algebraMap k F x / u) (by simpa [x0] using div_mem (IntermediateField.algebraMap_mem _ x) m))
  have e' := congrArg g e
  simp only [Algebra.smul_def, map_mul, map_pow, map_sub, map_one, g1, g2] at e e' o ⊢
  generalize algebraMap k F x = X at e e' x0 u3 g2
  have : NeZero N := ⟨n⟩
  have w : (X ^ (β + 1) * g y * y) ^ N = 1 := by
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero (β + 1) x0) u1) (div_ne_zero u3 u0)) ?_
    have : (X ^ (β + 1)) ^ N * X ^ (β + 1) = X ^ c * X ^ c := by rw [← pow_succ, ← pow_mul, hc, pow_add]
    have b : (X / u) ^ β * u ^ β = X ^ β := by rw [← mul_pow, div_mul_cancel₀ _ u0]
    have a : u * u⁻¹ = 1 := mul_inv_cancel₀ u0
    have f := congrArg₂ (· * ·) e e'
    simp only [mul_pow, div_eq_mul_inv, pow_succ X β] at *
    generalize g y ^ N = A, y ^ N = B, u⁻¹ ^ β = C, u⁻¹ = v, (X ^ β) ^ N = D, X ^ N = E, X ^ β = Y, X ^ c = Z, u ^ β = U at *
    linear_combination A * B * (u - 1) * (u - X) * v * this - f - (u - X) * (X * v - X) * b + (Z * Z * A * B * (u - 1) - Y * X * (u - X)) * a
  obtain ⟨b, -, f⟩ := (z.map_of_injective (algebraMap k F).injective).eq_pow_of_pow_eq_one (ξ := (X ^ (β + 1) * g y * y)⁻¹) (by rw [inv_pow, w, inv_one])
  have q : ∀ b : ℕ, (d ^ b).1 y = algebraMap k F ζ ^ b * y := fun b => by
    induction b with
    | zero => simp
    | succ b i => rw [pow_succ, Subgroup.coe_mul, AlgEquiv.mul_apply, o, map_mul, geometric_apply_algebraMap, i, pow_succ', mul_assoc]
  refine ⟨⟨((d ^ b).1.toRingEquiv.trans g, 1), fun c => (congrArg g (geometric_apply_algebraMap _ c)).trans (g1 c)⟩, rfl, (congrArg g (ge_fixes_of_mem _ (mem_adjoin_simple_self k u))).trans g2, ?_⟩
  show _ * g ((d ^ b).1 y) * _ = _
  rw [q, map_mul, map_pow, g1, f, mul_left_comm, mul_assoc]
  exact inv_mul_cancel₀ (by rintro r; simp [r, n] at w)
theorem exists_involution_sq_inner {k F Q : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Group Q] [TopologicalSpace Q] {u : F} {x : k} {h : Ge k⟮u⟯ →* Q} (x0 : x ≠ 0) (f2 : Function.Surjective h) (ι : Q ≃ₜ* Q) {i : ConstantPreservingAutomorphisms k F}
    (i1 : i.1.2 = 1) (i2 : i.1.1 u = algebraMap k F x / u) {o : Q} (ho : CarriesFunctionTo i.1.1 (fun s => o * ι (h s) * o⁻¹) h) : ∃ o, ∀ q, ι (ι q) = o * q * o⁻¹ := by
  have ic : ∀ c, i.1.1 (algebraMap _ F c) = algebraMap k F c := fun c => by rw [i.2, i1]; rfl
  obtain ⟨r, hr⟩ := ge_fix (C := k⟮u⟯) (i.1.1 * i.1.1) (AbsoluteGenusZero.ringAut_eq_of_mem_adjoin _ 1 {u} (fun _ b => b ▸ by
    show i.1.1 (i.1.1 u) = u
    rw [i2, map_div₀, ic, i2]
    exact div_div_cancel₀ (by simpa using x0)) fun c => (congrArg i.1.1 (ic c)).trans (ic c))
  replace hr : ∀ z, i.1.1 (i.1.1 z) = r.1 z := hr
  have K : k⟮u⟯ ≤ (k⟮u⟯.toSubfield.comap i.1.1.toRingHom).toIntermediateField fun c => show i.1.1 _ ∈ k⟮u⟯ from (ic c).symm ▸ IntermediateField.algebraMap_mem _ c :=
    adjoin_simple_le_iff.2 (show i.1.1 u ∈ k⟮u⟯ from i2 ▸ div_mem (IntermediateField.algebraMap_mem _ x) (mem_adjoin_simple_self _ u))
  refine ⟨(o * ι o)⁻¹ * h r, f2.forall.2 fun s => ?_⟩
  obtain ⟨v, hv⟩ := exists_geometric_conj₂ i.1.1 (fun z a => by
    have a' : r.1 z ∈ k⟮u⟯ := hr z ▸ K a
    rwa [r.1.injective (ge_fixes_of_mem r a')] at a') s
  have := ho v (r * s * r⁻¹) (i.1.1.surjective.forall.2 fun z => by rw [hv, hr, hr]; simp)
  simp only [ho s v hv, map_mul, map_inv] at this
  rw [mul_assoc, mul_assoc, mul_inv_rev _ (h r), ← mul_assoc (h s), ← mul_assoc (h r), ← mul_assoc (h r), this]
  group
theorem kgH.all {p : ℕ} [Fact p.Prime] {k F Q B : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] [Group Q] [TopologicalSpace Q] [Pf Q] {S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q} {u : F} {x : k}
    {h : Ge k⟮u⟯ →* Q} (H : kgH S x h) (hp : p ≠ 2) [Field B] {ψ : Q →* B} {θ : B} {m β : ℕ} (lc : IsLocallyConstant ψ) (t0 : IsPrimitiveRoot θ (p ^ m)) (t3 : ψ (S.c 3 (ofAdd 1)) = θ) (t1 : ψ (S.c 1 (ofAdd 1)) = θ⁻¹)
    (t2 : ψ (S.c 0 (ofAdd 1)) = θ ^ β) : ∃ (ζ : k) (y : F) (c : ℕ) (d : _) (i : ConstantPreservingAutomorphisms k F), IsPrimitiveRoot ζ (p ^ m) ∧ h d = S.c 3 (ofAdd 1) ∧ d.1 y = ζ • y ∧ i.1.2 = 1 ∧ i.1.1 u = algebraMap k F x / u ∧
      x ^ c • y ^ p ^ m * (u - 1) = u ^ β * (u - algebraMap _ F x) ∧ x ^ (β + 1) • i.1.1 y * y = 1 ∧ ∀ s, s.1 y = y ↔ ψ (h s) = 1 := by
  have x0 := H.x0
  have n : p ^ m ≠ 0 := NeZero.ne _
  obtain ⟨ζ, w, K, z, w0, we, kc, ka, k3, k1, k0⟩ := H.chr m β
  obtain ⟨c, hc⟩ : Even ((β + 1) * (p ^ m + 1)) := (((Fact.out : p.Prime).odd_of_ne_two hp).pow.add_one).mul_left _
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ c)⁻¹ n.bot_lt
  have b0 : b ≠ 0 := fun z => inv_ne_zero (pow_ne_zero c x0) (by rw [← hb, z, zero_pow n])
  have ye : x ^ c • (b • w) ^ p ^ m * (u - 1) = u ^ β * (u - algebraMap _ F x) := by rw [smul_pow, smul_smul, hb, mul_inv_cancel₀ (pow_ne_zero _ x0), one_smul, we]
  have ya : ∀ s, s.1 (b • w) = (K (h s)).1 • b • w := fun s => by simp only [Algebra.smul_def, map_mul, geometric_apply_algebraMap, ka, mul_left_comm]
  have y0 : b • w ≠ 0 := smul_ne_zero b0 w0
  generalize b • w = y at ye ya y0
  have yk : ∀ s, s.1 y = y ↔ ψ (h s) = 1 := fun s => by
    rw [← eq_one_iff_of_cusp_values S n z t0 kc lc k3 k1 k0 t3 t1 t2, ya, Algebra.smul_def, mul_left_eq_self₀, or_iff_left y0, map_eq_one_iff _ (algebraMap k F).injective, Units.val_eq_one]
  obtain ⟨d, hd⟩ := H.hs (S.c 3 (ofAdd 1))
  have dy : d.1 y = ζ.1 • y := by rw [ya, hd, k3]
  have z' := IsPrimitiveRoot.coe_units_iff.2 z
  obtain ⟨i, i1, i2, i3⟩ := H.inv n hc z' ye dy
  exact ⟨ζ, y, c, d, i, z', hd, dy, i1, i2, ye, i3, yk⟩
theorem fibreKummerCovering_holds : FibreKummerCovering := by
  rintro p _ Ω F _ _ t _ _ _ X j V e u x h β m ψ hp x0 x1 cv ⟨f1, f2, f3, f4, f5⟩ ⟨lc, θ, t0, t3, t1, t2⟩
  have H : kgH X.A.N.S x h := ⟨x0, x1, cv, f1, f2, f3, f4⟩
  obtain ⟨ζ, y, c, d, i, z', hd, dy, i1, i2, ye, i3, yk⟩ := H.all hp lc t0 t3 t1 t2
  obtain ⟨o, ho⟩ := (f5 i).1 i1 i2
  obtain ⟨cv', ω, hω⟩ := H.om ψ.ker yk
  refine ⟨exists_involution_sq_inner x0 f2 X.io i1 i2 ho, ζ, y, c, β + 1, d, i, o, ω, z', cv', hd, dy, i1, ?_, ho, ye, i3, yk, fun a f a1 _ => ?_⟩
  · rw [i2, Algebra.smul_def, div_eq_mul_inv]
  · exact hω a.1.1 f fun z => (a1 z).1
end ProPGrothendieck.FourPuncturedLine.K
