import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BasePointFamily.FiniteDetectingSet
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFieldsProofs.SimultaneousPreimages
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime]

theorem isLocalHom_of_finite {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [Finite (ResidueField B)] (f : A →+* B) : IsLocalHom f := by
  let g := (residue B).comp f
  have hf : IsField g.range := Finite.isField_of_domain g.range
  let _ := hf.toField
  have hm : (RingHom.ker g.rangeRestrict).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ g.rangeRestrict_surjective
  rw [RingHom.ker_rangeRestrict] at hm
  refine ⟨fun a h => by_contra fun ha => ?_⟩
  have : a ∈ RingHom.ker g := (eq_maximalIdeal hm).ge ha
  exact (mem_maximalIdeal _).1 ((residue_eq_zero_iff _).1 this) h

section
variable {ν : Type} {Z : ν → Type} [∀ n, CommRing (Z n)] [∀ n, CA.IsCNL (Z n)] [∀ n, Finite (ResidueField (Z n))]
  {P : Type} [CommRing P] [CA.IsCNL P] (φ : ∀ n, P →+* Z n)

theorem closed_range (c : ∀ n, Z n) (h : ∀ (F : Finset ν) (k : ℕ), ∃ r, ∀ n ∈ F, c n - φ n r ∈ maximalIdeal (Z n) ^ k) :
    ∃ r, ∀ n, φ n r = c n := by
  classical
  let J : Finset ν × ℕ → Ideal (∀ n, Z n) := fun x =>
    ⨅ n ∈ x.1, (maximalIdeal (Z n) ^ x.2).comap (Pi.evalRingHom Z n)
  have mJ : ∀ x y, y ∈ J x ↔ ∀ n ∈ x.1, y n ∈ maximalIdeal (Z n) ^ x.2 := fun x y => by simp [J]
  have hd : Directed (· ≥ ·) J := fun a b => ⟨(a.1 ∪ b.1, max a.2 b.2),
    fun y hy => (mJ _ _).2 fun n hn => Ideal.pow_le_pow_right (le_max_left _ _) ((mJ _ _).1 hy n (Finset.mem_union_left _ hn)),
    fun y hy => (mJ _ _).2 fun n hn => Ideal.pow_le_pow_right (le_max_right _ _) ((mJ _ _).1 hy n (Finset.mem_union_right _ hn))⟩
  obtain ⟨r, hr⟩ := CA.chevalley_closed (RingHom.pi φ) J hd (eq_bot_iff.2 fun y hy => funext fun n => by
      have := fun k => (mJ ({n}, k) y).1 (Ideal.mem_iInf.1 hy _) n (Finset.mem_singleton_self n)
      have e := Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (Z n)).ne_top
      exact (Ideal.mem_bot).1 (e ▸ Ideal.mem_iInf.2 this))
    (fun x => ⟨x.2, fun a ha => (mJ _ _).2 fun n _ =>
      have := isLocalHom_of_finite (φ n)
      Ideal.pow_right_mono (((IsLocalRing.local_hom_TFAE (φ n)).out 1 3).1 this) _
        (Ideal.map_pow (φ n) _ _ ▸ Ideal.mem_map_of_mem _ ha)⟩) c
    fun x => (h x.1 x.2).imp fun r hr => (mJ _ _).2 hr
  exact ⟨r, fun n => congrFun hr n⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : ℕ}

omit [∀ n, Finite (ResidueField (Z n))] in
theorem mul_entry {R : Type} [CommRing R] {I J : Ideal R} {A B : ArtinAllFields.Gal.Mat N R} (hA : ∀ i j, A i j ∈ I)
    (hB : ∀ i j, B i j ∈ J) (i j) : (A * B) i j ∈ I * J := by
  rw [Matrix.mul_apply]; exact sum_mem fun l _ => Ideal.mul_mem_mul (hA i l) (hB l j)

omit hp in
theorem pow_prime_entry {R : Type} [CommRing R] [IsLocalRing R] (hpR : (p : R) ∈ maximalIdeal R)
    {X : ArtinAllFields.Gal.Mat N R} {k : ℕ} (hX : ∀ i j, (X - 1) i j ∈ maximalIdeal R ^ (k + 1)) :
    ∀ i j, (X ^ p - 1) i j ∈ maximalIdeal R ^ (k + 1 + 1) := by
  have hX' : ∀ i j, (X - 1) i j ∈ maximalIdeal R := fun i j => Ideal.pow_le_self k.succ_ne_zero (hX i j)
  have h1 : ∀ l : ℕ, ∀ i j, (X ^ l - 1) i j ∈ maximalIdeal R := by
    intro l
    induction l with
    | zero => intro i j; rw [pow_zero, sub_self]; exact zero_mem _
    | succ l il =>
      intro i j
      rw [show X ^ (l + 1) - 1 = (X ^ l - 1) * X + (X - 1) by rw [pow_succ, sub_mul, one_mul]; abel, Matrix.add_apply,
        Matrix.mul_apply]
      exact add_mem (sum_mem fun t _ => Ideal.mul_mem_right _ _ (il i t)) (hX' i j)
  intro i j
  rw [← mul_geom_sum, pow_succ (maximalIdeal R)]
  refine mul_entry hX (fun i j => ?_) i j
  rw [show (∑ l ∈ Finset.range p, X ^ l) = (∑ l ∈ Finset.range p, (X ^ l - 1)) + (p : ArtinAllFields.Gal.Mat N R) by simp,
    Matrix.add_apply, Matrix.sum_apply]
  refine add_mem (sum_mem fun l _ => h1 l i j) ?_
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_apply]
  split <;> simp [hpR]

theorem pow_entry {R : Type} [CommRing R] [IsLocalRing R] (hpR : (p : R) ∈ maximalIdeal R)
    {M : ArtinAllFields.Gal.Mat N R} (hM : ∀ i j, (M - 1) i j ∈ maximalIdeal R) (k : ℕ) :
    ∀ i j, (M ^ p ^ k - 1) i j ∈ maximalIdeal R ^ (k + 1) := by
  induction k with
  | zero => intro i j; simpa only [Nat.zero_add, pow_zero, pow_one] using hM i j
  | succ k ih =>
    intro i j
    rw [pow_succ p, pow_mul]
    exact pow_prime_entry hpR ih i j

omit [IsTopologicalGroup G] in
theorem eq_one {R : Type} [CommRing R] [CA.IsCNL R] (hpR : (p : R) ∈ maximalIdeal R) {x : G → ArtinAllFields.Gal.Mat N R}
    (hx : IsLift x) : x 1 = 1 := by
  have e : x 1 * x 1 = x 1 := by rw [← hx.mul, mul_one]
  ext i j
  refine sub_eq_zero.1 ((Ideal.mem_bot).1 ?_)
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top, Ideal.mem_iInf]
  intro k
  have := pow_entry hpR (M := x 1) (fun i j => (mem_maximalIdeal _).2 (hx.res 1 i j)) k i j
  rw [show x 1 ^ p ^ k = x 1 from IsIdempotentElem.pow_eq e (pow_pos hp.out.pos k).ne'] at this
  exact Ideal.pow_le_pow_right k.le_succ this

omit [Group G] [IsTopologicalGroup G] in
theorem eventually_entry {R : Type} [CommRing R] [IsLocalRing R] {x : G → ArtinAllFields.Gal.Mat N R}
    (h : IsCont R x) (k : ℕ) (t : G) : ∀ᶠ t' in nhds t, ∀ i j, (x t' - x t) i j ∈ maximalIdeal R ^ k := by
  obtain ⟨M, -, -, hM⟩ := h
  refine (hM k t).mono fun t' ht i j => ?_
  have := IsCont.map_mem_smul (Matrix.entryLinearMap R R i j) (P := (⊤ : Ideal R)) (fun _ _ => Submodule.mem_top) ht
  rw [smul_eq_mul, Ideal.mul_top, ringJacobson_eq_maximalIdeal] at this
  exact this

theorem exists_common [∀ n, IsDomain (Z n)] (hpZ : ∀ n, (p : Z n) ∈ maximalIdeal (Z n)) (π : P) (hπ : ∀ n, φ n π ≠ 0)
    (Γ : Finset G)
    (hΓ : ∀ (Q : Type) [Monoid Q] [Finite Q] (f : G →* Q), IsOpen {x : G | f x = 1} →
      (∀ x, ∃ e : ℕ, f x ^ p ^ e = 1) → ∀ T : Submonoid Q, (∀ γ ∈ Γ, f γ ∈ T) → ∀ x, f x ∈ T)
    (x : ∀ n, G → ArtinAllFields.Gal.Mat N (Z n)) (hx : ∀ n, IsLift (x n))
    (hdiv : ∀ n s i j, ∃ c, φ n π * c = (x n s - 1) i j)
    (hg : ∀ γ ∈ Γ, ∀ i j, ∃ r, ∀ n, φ n π * φ n r = (x n γ - 1) i j) (s : G) (i j : Fin (N + 1)) :
    ∃ r, ∀ n, φ n π * φ n r = (x n s - 1) i j := by
  classical
  choose c hc using hdiv
  suffices ∃ r, ∀ n, φ n r = c n s i j from this.imp fun r hr n => by rw [hr, hc]
  refine closed_range φ _ fun F k => ?_
  choose A hA using fun n => IsCont.artinRees (maximalIdeal (Z n)) (N := (⊤ : Ideal (Z n))) (IsNoetherian.noetherian _)
    (Ideal.span {φ n π}) k
  let K := F.sup A + 1
  let mk := fun n : F => Ideal.Quotient.mk (maximalIdeal (Z n.1) ^ K)
  let Q := ∀ n : F, ArtinAllFields.Gal.Mat N (Z n.1 ⧸ maximalIdeal (Z n.1) ^ K)
  let Ψ : ArtinAllFields.Gal.Mat N P →* Q := MonoidHom.pi fun n => (((mk n).comp (φ n.1)).mapMatrix).toMonoidHom
  let f : G →* Q :=
    { toFun := fun s n => (x n.1 s).map (mk n)
      map_one' := funext fun n => by rw [eq_one (hpZ _) (hx _)]; exact Matrix.map_one _ (map_zero _) (map_one _)
      map_mul' := fun a b => funext fun n => by rw [(hx _).mul]; exact Matrix.map_mul }
  have fe : ∀ s n, f s n = (x n.1 s).map (mk n) := fun _ _ => rfl
  have sub : ∀ (n : F) (a b : ArtinAllFields.Gal.Mat N (Z n.1)), a.map (mk n) = b.map (mk n) ↔ ∀ i j, (a - b) i j ∈ maximalIdeal (Z n.1) ^ K :=
    fun n a b => by simp [← Matrix.ext_iff, mk, Ideal.Quotient.eq]
  have : ∀ n : F, Finite (Z n.1 ⧸ maximalIdeal (Z n.1) ^ K) := fun n =>
    have : Finite (Z n.1 ⧸ maximalIdeal (Z n.1)) := inferInstanceAs (Finite (ResidueField (Z n.1)))
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _
  have ho : IsOpen {x : G | f x = 1} := by
    refine isOpen_iff_mem_nhds.2 fun a ha => ?_
    have h1 : f 1 = 1 := map_one f
    filter_upwards [(Filter.eventually_all).2 fun n : F => eventually_entry (hx n.1).cont K a] with b hb
    refine (funext fun n => ?_ : f b = f a).trans ha
    exact (sub n _ _).2 (hb n)
  have hpg : ∀ x, ∃ e : ℕ, f x ^ p ^ e = 1 := fun s => ⟨K, funext fun n => by
    rw [Pi.pow_apply, fe, Pi.one_apply, ← Matrix.map_pow, ← Matrix.map_one (mk n) (map_zero _) (map_one _)]
    exact (sub n _ _).2 fun i j => Ideal.pow_le_pow_right K.le_succ
      (pow_entry (hpZ _) (fun i j => (mem_maximalIdeal _).2 ((hx _).res s i j)) K i j)⟩
  let T : Submonoid (ArtinAllFields.Gal.Mat N P) :=
    { carrier := {X | ∃ R, X = 1 + π • R}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨R, rfl⟩ ⟨R', rfl⟩
        exact ⟨R + R' + π • (R * R'), by simp [mul_add, add_mul, smul_add, smul_smul]; abel⟩ }
  obtain ⟨_, ⟨R, rfl⟩, hR⟩ := hΓ Q f ho hpg (T.map Ψ) (fun γ hγ => by
    choose r hr using hg γ hγ
    refine ⟨_, ⟨Matrix.of r, rfl⟩, funext fun n => ?_⟩
    show ((1 + π • Matrix.of r).map ((mk n).comp (φ n.1))) = _
    rw [fe]
    ext a b
    have := hr a b n.1
    rw [Matrix.sub_apply, eq_sub_iff_add_eq] at this
    simp only [Matrix.map_apply, RingHom.comp_apply]
    refine congrArg (mk n) ?_
    rw [← this]
    by_cases h : a = b <;> simp [h, Matrix.one_apply, add_comm]) s
  refine ⟨R i j, fun n hn => ?_⟩
  have h := congrFun hR ⟨n, hn⟩
  change ((1 + π • R).map ((mk ⟨n, hn⟩).comp (φ n))) = _ at h
  rw [fe] at h
  have h' := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, RingHom.comp_apply] at h'
  have hd : φ n π * (c n s i j - φ n (R i j)) ∈ maximalIdeal (Z n) ^ A n := by
    refine Ideal.pow_le_pow_right (show A n ≤ K from (Finset.le_sup hn).trans (Nat.le_succ _)) ?_
    convert Ideal.Quotient.eq.1 h'.symm using 1
    rw [mul_sub, hc]
    by_cases h : i = j <;> simp [h] <;> ring
  have := hA n _ (by rwa [smul_eq_mul, Ideal.mul_top]) (Ideal.mem_span_singleton.2 ⟨_, rfl⟩)
  rw [smul_eq_mul, mul_comm, Ideal.mem_span_singleton_mul] at this
  obtain ⟨d, hd, e⟩ := this
  exact mul_left_cancel₀ (hπ n) e ▸ hd

end
end ArtinAllFieldsProofs.SimultaneousPreimages
end
