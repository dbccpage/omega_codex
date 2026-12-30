import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison
import Gln.GaussianModel.SteinbergForms.TrueCovers.Theorems

noncomputable section
namespace GeneralLinearForms.NoTransfers.TestFormPatching
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory Filter Topology SteinbergForms.Statement SteinbergForms.Actual NumberField
open SteinbergForms.Actual.Patch hiding Splits exists_pieces exists_generic exists_patched
open Automorphic (U)
open GaussianFoundations.Ideles (Place pnorm)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {n : ℕ} {f : CuspForm n}
variable [Integers.Large L] (world : Equipped L) (abs : IsAbsolute N) (three : 3 ≤ n) (pieces : Pieces f.satake)
include world abs three pieces

theorem exists_pieces (P : Finset ℕ) (big : ∀ p ∈ P, p.Prime) : ∃ (q : ℕ) (S : Subgroup Z) (ρ : Z → U n),
    S.Normal ∧ IsPiece N (fun p => (f.satake (place p)).sum) S ρ ∧ Patch.Splits N S q 1 ∧ ∀ p ∈ P, ¬p ∣ q ∧ Patch.Splits N S q p := by
  obtain ⟨F, _, _, β, q, H, irr, lift, ne, mem, split⟩ := pieces P big
  have := NeZero.mk ne
  have D := Descent.degs F
  obtain ⟨⟨Λ⟩, h⟩ := irr L Θ Z N world abs
  obtain ⟨d, ρ, eigen, strong⟩ := h Λ
  obtain rfl : d = n := by
    obtain ⟨w, one, ⟨⟨u, hu⟩, hv⟩, l⟩ := (D.inf.and_eventually (eigen.and lift)).exists
    have := congrArg Multiset.card ((hv u hu).trans (l one))
    rwa [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, CuspForm.satake, Multiset.card_map, Finset.card_val,
      Finset.card_fin] at this
  obtain ⟨σ, piece⟩ := exists_isPiece (N := N) (a := fun p => (f.satake (place p)).sum) Λ.isOpen 1 strong <| by
    filter_upwards [eventually_split ((Eventually.and eigen lift).mono fun _ e u f => And.intro (e.1.2 u f) e.2)] with p e θ f
    obtain ⟨w, k, roots, e⟩ := e θ f
    have pr : (pnorm w).Prime := k ▸ p.2
    have m : ((p : ℕ) : 𝓞 F) ∈ w.asIdeal := k ▸ Ideal.absNorm_mem _
    rw [Matrix.trace_eq_sum_roots_charpoly, roots, e ((D.deg w).2.1 pr),
      (D.mem p (place p) (Maass.Legs.mem_primesAbove.1 (Forms.mem_above_rat.2 rfl)) w).1 m]
    simp
  obtain ⟨κ, o, res⟩ := exists_residue world abs q
  let S := H.comap κ
  replace o : IsOpen (S : Set Z) := Subgroup.isOpen_mono (Subgroup.ker_le_comap ..) o
  have splits {a : ℕ} (h : ∀ u, Units.val u = (a : ZMod q) → u ∈ H) : Patch.Splits N S q a :=
    res.mono fun p e k θ f => h _ ((e θ f).trans ((ZMod.natCast_eq_natCast_iff ..).2 k))
  refine ⟨q, S, σ, inferInstance, piece.mono o (le_of_frobenius (N := N) o Λ.isOpen ?_), splits (by simp), fun p m => ?_⟩
  · filter_upwards [res, Λ.eventually_prime] with p res prime θ f
    obtain ⟨w, m, dvd, -⟩ := prime θ f
    have e := (D.mem p (place p) (Maass.Legs.mem_primesAbove.1 (Forms.mem_above_rat.2 rfl)) w).1 (Maass.Legs.mem_primesAbove.1 m)
    have := split w ⟨_, θ.2, (res θ f).trans (by rw [e]; exact congrArg _ (pnorm_place p).symm)⟩
    simpa using (dvd 1).2 (((D.deg w).1.trans this).dvd)
  · obtain ⟨x, hx, e⟩ := mem p m
    exact ⟨(big p m).coprime_iff_not_dvd.1 ((ZMod.isUnit_iff_coprime ..).1 ⟨x, e⟩), splits fun u h => Units.ext (h.trans e.symm) ▸ hx⟩

theorem exists_generic : ∀ᶠ p : Nat.Primes in cofinite, ∀ (T : Subgroup Z) (m : ℕ), m ≠ 0 → IsOpen (T : Set Z) → Patch.Splits N T m 1 → ∃ (q : ℕ) (S : Subgroup Z) (ρ : Z → U n),
    S.Normal ∧ IsPiece N (fun p => (f.satake (place p)).sum) S ρ ∧ Patch.Splits N S q 1 ∧ (∀ z, ∃ s ∈ S, s⁻¹ * z ∈ T) ∧ ¬p.1 ∣ q ∧ Patch.Splits N S q p := by
  have h := exists_pieces world abs three pieces
  filter_upwards [] with p T m ne o splits
  have := NeZero.mk ne
  choose r big prime val using fun u : (ZMod m)ˣ => Nat.forall_exists_prime_gt_and_eq_mod u.isUnit 0
  obtain ⟨q, S, ρ, normal, piece, one, all⟩ := h (insert p.1 (.image r .univ))
    ((Finset.forall_mem_insert ..).2 ⟨p.2, Finset.forall_mem_image.2 fun u _ => prime u⟩)
  refine ⟨q, S, ρ, normal, piece, one, fun z => ?_, all _ (Finset.mem_insert_self ..)⟩
  obtain ⟨κ, k, res⟩ := exists_residue world abs m
  have le : κ.ker ≤ T := le_of_frobenius k o <| (res.and splits).mono fun p e θ f =>
    e.2 ((ZMod.natCast_eq_natCast_iff ..).1 (by rw [← e.1 θ f, κ.mem_ker.1 θ.2]; simp)) θ f
  obtain ⟨apart, mem⟩ := all (r (κ z)) (by simp)
  obtain ⟨s, ⟨prime, same⟩, e⟩ := ((Nat.frequently_atTop_prime_and_modEq (q := q * m) (mul_ne_zero (fun z => apart (by simp [z])) ne)
    (.mul_right ((prime _).coprime_iff_not_dvd.2 apart) ((ZMod.isUnit_iff_coprime ..).1 ⟨_, (val _).symm⟩))).and_eventually (eventually_prime (res.and mem))).exists
  have f := isFrobenius_frob N ⟨s, prime⟩
  exact ⟨_, (e prime).2 (same.of_mul_right _) _ f, le (κ.eq_iff.1 (Units.ext
    (((e prime).1 _ f).trans (((ZMod.natCast_eq_natCast_iff ..).2 (same.of_mul_left _)).trans (val _))).symm))⟩

theorem exists_patched : ∃ τ : Z →ₜ* U n, ∀ᶠ p : Nat.Primes in cofinite, ∃ q S, IsPiece N (fun p => (f.satake (place p)).sum) S τ ∧ ¬p.1 ∣ q ∧ Patch.Splits N S q p := by
  have : NeZero n := ⟨by omega⟩
  have all := exists_generic world abs three pieces
  obtain ⟨p, get⟩ := all.exists
  have ne {q} (h : ¬p.1 ∣ q) : q ≠ 0 := fun z => h (by simp [z])
  obtain ⟨q, T, _, -, k, t, -, a, -⟩ := get ⊤ 1 one_ne_zero isOpen_univ (by simp [Patch.Splits])
  obtain ⟨r, S, _, _, h, s, top, b, -⟩ := get T q (ne a) k.isOpen t
  obtain ⟨τ, h, k⟩ := h.patch k top
  refine ⟨τ, all.mono fun p get => ?_⟩
  obtain ⟨m, V, _, -, j, -, apart, rest⟩ := get (S ⊓ T) _ (mul_ne_zero (ne a) (ne b)) (h.isOpen.inter k.isOpen)
    ((Eventually.and s t).mono fun _ e c θ f => ⟨e.1 (c.of_mul_left _) θ f, e.2 (c.of_mul_right _) θ f⟩)
  exact ⟨m, V, j.third h k top apart, rest⟩

theorem exists_rational (Λ : Labels N ℚ) : ∃ ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ, FiniteCoverTheory.Statement.HasEigenvalues Λ ρ f.satake ∧ IsStrong ρ := by
  obtain ⟨τ, all⟩ := exists_patched world abs three pieces
  let ρ := τ.comp ⟨Λ.group.subtype, continuous_subtype_val⟩
  obtain ⟨_, inf⟩ := FiniteCoverTheory.Main.setting.infinite N world
  obtain ⟨frob, spec⟩ := (FiniteCoverTheory.Main.setting.labels world abs inf ℚ).2 Λ
  obtain ⟨β, eigen⟩ := spec n ρ
  have same := NoExceptions.out f world three (f.eigen.mono fun v => RamanujanBound.Main.ramanujan n ℚ v _ _ f.cusp) ⟨_, _, Λ, _, ρ, eigen⟩ <|
    eventually_place.1 <| all.mono fun p ⟨q, S, h, apart, splits⟩ => ⟨q, by simpa, eventually_place.1 <| by
      filter_upwards [h.trace, splits, eventually_place.2 (frob.and eigen)] with r trace splits ⟨⟨u, k⟩, e⟩ c
      obtain ⟨s, θ, m, f, pow⟩ := k.power
      obtain rfl : r = s := Subtype.ext ((pnorm_place r).symm.trans (Forms.pnorm_of_mem m))
      obtain rfl : u = θ := by rwa [Forms.primeDegree_rat, pow_one] at pow
      rw [← e u k, ← Matrix.trace_eq_sum_roots_charpoly]
      exact (trace u (splits (by simpa using c) u f) f).symm⟩
  obtain ⟨_, _, _, h, -⟩ := all.exists
  obtain ⟨j, pos, mem⟩ := exists_pow_mem Λ.isOpen
  exact ⟨ρ, (Eventually.and eigen same).mono fun v e => e.2 ▸ e.1, fun k p M c => h.strong _ (mul_pos pos p) M fun z => pow_mul z j k ▸ c ⟨_, mem z⟩⟩

end GeneralLinearForms.NoTransfers.TestFormPatching

open Filter in
theorem GeneralLinearForms.NoTransfers.s_patchQ : GeneralLinearForms.NoTransfers.St_patchQ := by
  rintro m hm α φ ⟨⟨S, hf⟩, -⟩ h0 hz pieces L _ _ Θ Z N world abs
  let f : SteinbergForms.Statement.CuspForm m := ⟨φ, Grand.Cusp.isCuspForm_iff.2 ⟨h0, hf.1⟩, 1, fun z g => by
    refine Eq.trans ?_ ((hz z g).trans (by simp))
    congr 2
    refine Units.ext ?_
    show Matrix.scalar _ _ = Matrix.diagonal _
    rw [Matrix.scalar_apply]
    congr 1
    funext a
    simp, α, S.eventually_cofinite_notMem.mono hf.2⟩
  refine ⟨⟨LanglandsGroupTheory.Forms.rationalLabels N⟩, fun Λ => ?_⟩
  obtain ⟨ρ, e, s⟩ := TestFormPatching.exists_rational (f := f) world abs hm pieces Λ
  exact ⟨m, ρ, Λ.eventually_exists.and e, s⟩
