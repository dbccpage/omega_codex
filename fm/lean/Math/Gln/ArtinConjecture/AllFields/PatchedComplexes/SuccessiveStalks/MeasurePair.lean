import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.DerivativeCondition
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.SuccessiveStalks
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m N k : ℕ} {O A B R : Type} [CommRing O] [IsCoef p O] [CommRing A] [CommRing B] [CommRing R]
  {Pa : Patched E O} {Th : Theory E O} {j l : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H} {e : ℕ → Bool}

def Tri (K : Ideal R) (L L' M M' : R) : Prop := ∃ u w d, IsUnit u ∧ IsUnit w ∧ L - u * M ∈ K ∧ L' - (d * M + w * M') ∈ K

section
variable {K W : Ideal R} {L L' M M' : R}

theorem mem_congr (h : L - M ∈ K) : L ∈ K ↔ M ∈ K := by simp only [← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq.2 h]

theorem Tri.mem (h : Tri K L L' M M') : L ∈ K ↔ M ∈ K := let ⟨_, _, _, u, _, h, _⟩ := h; (mem_congr h).trans (K.unit_mul_mem_iff_mem u)

theorem Tri.both (h : Tri K L L' M M') : L ∈ K ∧ L' ∈ K ↔ M ∈ K ∧ M' ∈ K := by
  rw [h.mem]
  obtain ⟨_, _, d, _, w, _, h⟩ := h
  exact and_congr_right fun m => by rw [mem_congr h, K.add_mem_iff_right (K.mul_mem_left d m), K.unit_mul_mem_iff_mem w]

theorem q_mem (h : (p : R) ∈ K) : (F.q : R) ∈ K := by
  obtain ⟨n, h0, e⟩ := F.q_spec
  rw [e, Nat.cast_pow]; exact K.pow_mem_of_mem h _ h0

variable [IsLocalRing R]

theorem Tri.pair (h : Tri W L L' M M') (le : W ≤ maximalIdeal R) (P : Common.IsPair W M M') : Common.IsPair W L L' := by
  obtain ⟨u, w, d, hu, hw, h1, h2⟩ := h
  have m := (Tri.both ⟨u, w, d, hu, hw, le h1, le h2⟩).2 ⟨P.1, P.2⟩
  refine ⟨m.1, m.2, fun a b k => ?_⟩
  obtain ⟨x, y⟩ := P.indep (a * u + b * d) (b * w) (by
    convert Ideal.sub_mem _ k (Ideal.mem_sup_left (W.add_mem (W.mul_mem_left a h1) (W.mul_mem_left b h2))) using 1; ring)
  rw [Ideal.mul_unit_mem_iff_mem _ hw] at y
  rw [Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ y), Ideal.mul_unit_mem_iff_mem _ hu] at x
  exact ⟨x, y⟩

theorem pair_mono (P : Common.IsPair W M M') (le : K ≤ W) : Common.IsPair K M M' := ⟨P.1, P.2, fun a b k => P.3 a b (sup_le_sup_right le (maximalIdeal R ^ 2) k)⟩

theorem tri_mul [PComplete p R] (u : (Iwasawa R S.LevelClassGroup)ˣ) {μ} (h : L - S.int (u.1 * μ) 1 ∈ K) (h' : L' - S.int (u.1 * μ) F.dε ∈ K) : Tri K L L' (aug R _ μ) (S.int μ F.dε) := by
  rw [int_one, map_mul] at h; rw [int_dε_mul] at h'
  have := u.isUnit.map (aug R _)
  exact ⟨_, _, _, this, notMem_maximalIdeal.1 fun k => (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ (q_mem (PComplete.mem_maximalIdeal p R)))).1 k this, h, h'⟩

theorem pair_der {D D'} (h : Sheet.IsDer (residue R) D) (h' : Sheet.IsDer (residue R) D') (le : W ≤ Sh.firstOrderComap h ⊥) (le' : W ≤ Sh.firstOrderComap h' ⊥)
    (z : residue R M = 0) (z' : residue R M' = 0) (ne : D M * D' M' - D' M * D M' ≠ 0) : Common.IsPair W M M' := by
  refine ⟨(residue_eq_zero_iff _).1 z, (residue_eq_zero_iff _).1 z', fun a b k => ?_⟩
  have H {D} (h : Sheet.IsDer (residue R) D) (le : W ≤ Sh.firstOrderComap h ⊥) : residue R a * D M + residue R b * D M' = 0 := by
    have : maximalIdeal R ^ 2 ≤ Sh.firstOrderComap h ⊥ := by
      rw [sq, Ideal.mul_le]
      intro a ha b hb
      rw [← residue_eq_zero_iff] at ha hb
      constructor <;> simp only [h.mul, map_mul, ha, hb, zero_mul, add_zero, Ideal.mem_bot]
    simpa only [h.add, h.mul, z, z', zero_mul, add_zero, Ideal.mem_bot] using (sup_le le this k).2
  constructor <;> refine (residue_eq_zero_iff _).1 (mul_left_cancel₀ ne ?_)
  · linear_combination D' M' * H h le - D M' * H h' le'
  · linear_combination D M * H h' le' - D' M * H h le

omit [IsLocalRing R] in
theorem null [PComplete p R] (hU : S.HasSplitArtinAndInjectiveUnits) {μ ν : Iwasawa R S.LevelClassGroup} (h : μ - ν ∈ K.map (algebraMap R _) ⊔ tors R S.LevelClassGroup) :
    S.int μ 1 - S.int ν 1 ∈ K ∧ S.int μ F.dε - S.int ν F.dε ∈ K ∧ ((p : R) ∈ K → ∀ b : S.U₀, S.der μ (S.kummerClass b) - S.der ν (S.kummerClass b) ∈ K) := by
  have ku (b : S.U₀) := (BaseChange₃.isKummer_kummerClass_of_hypU hU b.2.1).1
  let I {f} (hf : S.IsFn f) : Iwasawa R S.LevelClassGroup →ₗ[R] R := ⟨⟨(S.int · f), S1.int_plus hf⟩, fun r μ => by unfold Fld.Lev.int; dsimp only; rw [moment_smul_left _ hf.continuous]; rfl⟩
  let N {f} (hf : S.IsFn f) := Submodule.comap (I hf) K
  let J : Ideal (Iwasawa R S.LevelClassGroup) :=
    { carrier := {t | aug R _ t ∈ K ∧ t ∈ N isFn_dε ∧ ((p : R) ∈ K → ∀ b, t ∈ N (isFn_val (ku b)))}
      zero_mem' := ⟨by simp, zero_mem _, fun _ _ => zero_mem _⟩
      add_mem' := fun x y => ⟨by rw [map_add]; exact add_mem x.1 y.1, add_mem x.2.1 y.2.1, fun h b => add_mem (x.2.2 h b) (y.2.2 h b)⟩
      smul_mem' := fun c t x => ⟨by rw [smul_eq_mul, map_mul]; exact K.mul_mem_left _ x.1,
        show S.int (c * t) F.dε ∈ K by rw [int_dε_mul]; exact K.add_mem (K.mul_mem_left _ x.1) (K.mul_mem_left _ x.2.1),
        fun h b => (mem_congr (K.mem_of_dvd (der_mul c t (ku b)) h)).2 (K.add_mem (K.mul_mem_left _ x.1) (K.mul_mem_left _ (x.2.2 h b)))⟩ }
  have le : K.map (algebraMap R _) ⊔ tors R S.LevelClassGroup ≤ J := by
    refine sup_le (Ideal.map_le_of_le_comap fun r m => ?_) (augIdeal_le.2 fun g m => ?_)
    · have k {f} (hf : S.IsFn f) : I hf (algebraMap R _ r) ∈ K := by rw [Algebra.algebraMap_eq_smul_one, map_smul]; exact K.mul_mem_right _ m
      exact ⟨by simpa, k isFn_dε, fun _ b => k (isFn_val (ku b))⟩
    have k {f} (hf : S.IsFn f) (z : ∀ g, IsOfFinOrder (S.toCl g) → f g = 0) : of R g - 1 ∈ N hf := by
      have k {g : S.LevelClassGroup} (m : IsOfFinOrder g) : S.int (of R g) f ∈ K := by
        rw [Fld.Lev.int, measureIntegral_of hf.continuous, Function.comp_apply, z _ (by rwa [S.toCl_out])]; simp
      rw [← map_one (of R (G := S.LevelClassGroup))]; exact (N hf).sub_mem (k m) (k .one)
    exact ⟨by simp, k isFn_dε fun _ => S1.dε_torsion', fun _ b => k (isFn_val (ku b)) fun g m => by simp [b.2.2 g m]⟩
  have k {f} {hf : S.IsFn f} (m : μ - ν ∈ N hf) : I hf μ - I hf ν ∈ K := by rwa [← map_sub]
  exact ⟨by rw [int_one, int_one, ← map_sub]; exact (le h).1, k (hf := isFn_dε) (le h).2.1, fun m b => k (hf := isFn_val (ku b)) ((le h).2.2 m b)⟩
end

theorem first_moments {μ : Iwasawa σ.B S.LevelClassGroup} {u : (Iwasawa σ.B S.LevelClassGroup)ˣ}
    (h : μ - u * specialPointMeasure σ ∈ (Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ).map (algebraMap σ.B _) ⊔ tors σ.B S.LevelClassGroup) :
    ∃ x y : σ.Λˣ, σ.π (S.int μ 1) = x * σ.eis.L ∧ σ.eis.L ∣ σ.π (S.int μ F.dε) - y * σ.eis.L' ∧
      ∀ b : S.U₀, σ.π (S.der μ (S.kummerClass b)) - x * σ.eis.dL b ∈ Ideal.span {(p : σ.Λ), σ.eis.L} := by
  have := (Sh.spot_near σ).pComplete
  have hU := BaseChange₃.hypU_of_full σ.large.toFull
  have lo := Sh.low_le.1 σ.ker.ge
  have k (K : Ideal σ.Λ) := null (K := K.comap σ.π) hU (sup_le_sup_right (Ideal.map_mono ((sup_le lo.1 lo.2.1).trans (Ideal.ker_le_comap _))) (tors σ.B S.LevelClassGroup) h)
  simp only [Ideal.mem_comap, RingHom.map_sub, map_natCast] at k
  have x := u.isUnit.map (aug σ.B _)
  have y : IsUnit (aug σ.B _ u.1 + F.q * S.int u.1 F.dε) := notMem_maximalIdeal.1 fun k => (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ (q_mem (PComplete.mem_maximalIdeal p σ.B)))).1 k x
  refine ⟨(x.map σ.π).unit, (y.map σ.π).unit, ?_, ⟨σ.π (S.int u.1 F.dε), ?_⟩, fun b => ?_⟩ <;> rw [IsUnit.unit_spec]
  · rw [sub_eq_zero.1 (k ⊥).1, int_one, map_mul, map_mul, σ.L_eq]
  · rw [sub_eq_zero.1 (k ⊥).2.1, int_dε_mul, σ.L_eq, σ.L'_eq]; simp only [RingHom.map_add, RingHom.map_mul]; ring
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 ((k _).2.2 (Ideal.mem_span_singleton_self _) b)
  obtain ⟨s, hs⟩ := map_dvd σ.π (der_mul u.1 (specialPointMeasure σ) (BaseChange₃.isKummer_kummerClass_of_hypU hU b.2.1).1)
  obtain ⟨t, ht⟩ := Sh.p_dvd_dL_sub_der_kummerClass_of_hypU σ hU b
  simp only [RingHom.map_sub, RingHom.map_add, RingHom.map_mul, map_natCast] at hs
  exact Ideal.mem_span_pair.2 ⟨r + s - σ.π (aug σ.B _ u.1) * t, σ.π (S.der u.1 (S.kummerClass b)), by rw [σ.L_eq]; linear_combination σ.π (aug σ.B _ u.1) * ht - hr - hs⟩

section
variable {x : Pt O (S.Tor N) R} {K 𝔯 𝔞 : Ideal R} {i : Fin N} {b : Bool} {μ : (F.G → ℤ_[p]) → R}

theorem eisFrom_le (hi : m ≤ N) : (eisFrom S m O k).map (x.pull (head S m N)) ≤ K ↔ (p : R) ∈ K ∧ ∀ i : Fin N, k ≤ i.1 → i.1 < m → (S.GlobalCharacterIdeal O i).map x ≤ K := by
  simp only [eisFrom, Ideal.map_sup, Ideal.map_iSup, sup_le_iff, iSup_le_iff, Sh.map_IU_pull_eq_castLE x hi, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
  exact and_congr_right' ⟨fun h i a b => h ⟨i, b⟩ a, fun h i a => h _ a i.2⟩

theorem u_mem (u : S.U) : (x.chr (S.emb i u) : R) - 1 ∈ (S.GlobalCharacterIdeal O i).map x := Sheet.map_globalCharacterIdeal_le_iff.1 le_rfl _ u.2

variable (h : IsRankStep S (fun u => (x.chr (S.emb i u) : R)) b μ 𝔯 𝔞)
include h
theorem exists_isUnit_and_sup_span_chr_eq : ∃ u : S.U, IsUnit (μ fun g => (S.kummerClass u g).val) ∧ 𝔞 ⊔ .span {(x.chr (S.emb i u) : R) - 1} = 𝔯 ⊔ (S.GlobalCharacterIdeal O i).map x ⊔ .span {μ 1 + if b then F.q * μ F.dε else 0} := by
  obtain ⟨_, -, s, -, st⟩ := h
  obtain ⟨u, -, un⟩ := s.unit
  exact ⟨u, un, by rw [CyclicPatchedModules.Sd.point_map_parameterIdeal_eq_span]; exact st.quot u un⟩

theorem le_iff_le_and_add_ite_mem (le : (S.GlobalCharacterIdeal O i).map x ≤ K) : 𝔞 ≤ K ↔ 𝔯 ≤ K ∧ μ 1 + (if b then F.q * μ F.dε else 0) ∈ K := by
  obtain ⟨u, -, e⟩ := exists_isUnit_and_sup_span_chr_eq h
  simpa only [sup_le_iff, Ideal.span_singleton_le_iff_mem, le, le (u_mem u), and_true, eq_iff_iff] using congrArg (· ≤ K) e

theorem le_iff_le_and_mem_of_prime_mem (le : (S.GlobalCharacterIdeal O i).map x ≤ K) (hp : (p : R) ∈ K) : 𝔞 ≤ K ↔ 𝔯 ≤ K ∧ μ 1 ∈ K := by
  rw [le_iff_le_and_add_ite_mem h le, K.add_mem_iff_left]
  split_ifs; exacts [K.mul_mem_right _ (q_mem hp), K.zero_mem]
end

variable (a : At Pa σ 𝔤 c) {K : Ideal a.R} {ν : Iwasawa a.R S.LevelClassGroup}

abbrev lk (l : Fin (n + 1)) := ((σ.δ.map a.f).pull (S.glob l.castSucc / S.glob l.succ)).zp

theorem ker_le : (RingHom.ker σ.π).map a.f ≤ maximalIdeal a.R := Ideal.map_le_of_le_comap (a.centre ▸ Ideal.ker_le_comap _)

theorem of_ker (le : (RingHom.ker σ.π).map a.f ≤ K) : (tors O _).map (σ.δ.map a.f) ≤ K ∧ (∀ i : Fin (n + 2), j.1 + 1 ≤ i.1 → (S.GlobalCharacterIdeal O i).map (σ.δ.map a.f) ≤ K) ∧
    ∀ l > j, lk a l S.zeta ∈ K ∧ lk a l S.zeta' ∈ K := by
  obtain ⟨-, x, y, z⟩ := Sh.low_le.1 (σ.ker.ge.trans (Ideal.le_comap_of_map_le le))
  simp only [Sheet.map_pt]
  exact ⟨Ideal.map_le_of_le_comap x, fun i h => Ideal.map_le_of_le_comap (y i h), z⟩

theorem tri_int_lk_zeta (h : a.IsNextZetaMeasure e l ν) (le : a.T e (l + 1) ≤ K) (hp : (p : a.R) ∈ K) (iu : ∀ i : Fin (n + 2), j.1 + 1 ≤ i.1 → i.1 < l.1 + 1 → (S.GlobalCharacterIdeal O i).map (σ.δ.map a.f) ≤ K) :
    Tri K (S.int ν 1) (S.int ν F.dε) (lk a l S.zeta) (lk a l S.zeta') := by
  obtain ⟨μ, as, h⟩ := h
  obtain ⟨u, rfl⟩ := as.symm
  have le := sup_le le ((eisFrom_le (by omega)).2 ⟨hp, iu⟩)
  rw [mul_comm] at h
  have := tri_mul u (le (h _ isFn_one)) (le (h _ isFn_dε))
  rwa [Pt.aug_taylor, ← apply_zetaMul isFn_dε] at this

theorem subsequentRankMeasure_of_update_of_lt (H : IsReal Pa Th) (lt : j < l) {b} (h : a.IsNextZetaMeasure (Function.update e (j + 1) b) l ν) : a.IsNextZetaMeasure e l ν := by
  suffices key : ∀ K : Ideal a.R, (p : a.R) ∈ K → ∀ m, j.1 + 1 ≤ m → m ≤ n + 1 → (∀ i : Fin (n + 2), j.1 + 1 ≤ i.1 → i.1 < m + 1 → (S.GlobalCharacterIdeal O i).map (σ.δ.map a.f) ≤ K) →
      a.T e (m + 1) ≤ K → a.T (Function.update e (j + 1) b) (m + 1) ≤ K by
    have k := (eisFrom_le (x := σ.δ.map a.f) (m := l + 1) (k := j + 1) (by omega)).1 (le_sup_right (a := a.T e (l + 1)))
    exact h.imp fun μ h => ⟨h.1, fun f hf => sup_le (key _ k.1 l lt (by omega) k.2 le_sup_left) le_sup_right (h.2 f hf)⟩
  intro K hp m lo hi iu le
  induction m, lo using Nat.le_induction with
  | base =>
    obtain ⟨μ, -, -, -, r⟩ := a.exists_isRankStep_first_rank H e
    have k (b) := le_iff_le_and_mem_of_prime_mem (x := σ.δ.map a.f) (r b) (iu j.succ le_rfl (by simp)) hp
    exact (k b).2 ((k (e (j + 1))).1 (by rwa [Function.update_eq_self]))
  | succ m lo ih =>
    have iu' (i a) (b : i.1 < m + 1) := iu i a (by omega)
    have k (e) : a.T e (m + 2) ≤ K ↔ a.T e (m + 1) ≤ K ∧ lk a ⟨m, hi⟩ S.zeta ∈ K := by
      obtain ⟨μ, la, r⟩ := a.exists_isRankStep_subsequent H e (i := ⟨m, hi⟩) lo
      have := le_iff_le_and_mem_of_prime_mem (x := σ.δ.map a.f) (r (e (m + 1))) (iu _ (by simp; omega) (by simp)) hp
      rw [Function.update_eq_self] at this
      exact this.trans (and_congr_right fun le => (tri_int_lk_zeta a la le hp iu').mem)
    exact (k _).2 (((k _).1 le).imp_left (ih (by omega) iu'))

scoped instance : CharP (ResidueField a.R) p := Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p a.R)

def fib (k : ℕ) : Ideal a.R := maximalIdeal _ ⊓ ⨅ (f) (D) (h : Sh.IsTwistingDerivation k (residue a.R) D f (σ.δ.map a.f)), Sh.firstOrderComap h.der ⊥

theorem le_fib : K ≤ fib a k ↔ K ≤ maximalIdeal _ ∧ ∀ f D (h : Sh.IsTwistingDerivation k (residue a.R) D f (σ.δ.map a.f)), K ≤ Sh.firstOrderComap h.der ⊥ := by simp only [fib, le_inf_iff, le_iInf_iff]

theorem map_IU_le_fib {i : Fin (n + 2)} (h : j.1 + 1 ≤ i.1) : (S.GlobalCharacterIdeal O i).map (σ.δ.map a.f) ≤ fib a k :=
  have le := (of_ker a (ker_le a)).2.1 i h; (le_fib a).2 ⟨le, fun _ _ h => h.map_IU_le_firstOrderComap (by rwa [ker_residue])⟩

theorem tors_fib : (tors O _).map (σ.δ.map a.f) ≤ fib a k :=
  have le := (of_ker a (ker_le a)).1; (le_fib a).2 ⟨le, fun _ _ h => h.tors_le (by rwa [ker_residue])⟩

theorem low_fib [IsLocalRing A] {y : Pt O (S.Tor k) A} (et : PEtale p y) {ι : A →+* a.R} (lo : IsLocalHom ι) (eq : y.map ι = (σ.δ.map a.f).pull (head S k _)) : (maximalIdeal A).map ι ≤ fib a k := by
  refine (le_fib a).2 ⟨((local_hom_TFAE ι).out 1 3).1 lo, fun f D h => Ideal.map_le_of_le_comap fun x m => ⟨(residue_eq_zero_iff _).2 (map_nonunit ι x m), ?_⟩⟩
  refine congrFun ((Sheet.IsDer.extend (z := (residue a.R).comp ι) (D := fun _ => 0) et ⟨by simp, by simp⟩).unique (y₂ := fun _ => 0)
    ⟨Sh.der_comp h.der ι, Sh.der_pt (p := p) (Sh.der_comp h.der (y.map ι)) fun t => ?_⟩ ⟨⟨by simp, by simp⟩, fun _ => rfl⟩) x
  change D (y.map ι (of O t)) = 0
  rw [eq, ← Pt.coe_chr, Pt.chr_pull, h.chr, Sh.tw_head]; simp

theorem isPair_fib_of_isLater (lt : j < l) (h : a.IsNextZetaMeasure e l ν) (le : a.T e (l + 1) ≤ fib a (l + 1)) : Common.IsPair (fib a (l + 1)) (S.int ν 1) (S.int ν F.dε) := by
  have hp : Ideal.span {(p : a.R)} ≤ fib a (l + 1) := by
    rw [le_fib]; simp only [Ideal.span_singleton_le_iff_mem]
    refine ⟨PComplete.mem_maximalIdeal p a.R, fun f D h => ⟨by simp, ?_⟩⟩
    simpa using (AddMonoidHom.mk' D h.der.add).map_nsmul (a := 1) (n := p)
  refine (tri_int_lk_zeta a h le (hp (Ideal.mem_span_singleton_self _)) fun i h _ => map_IU_le_fib a h).pair inf_le_left ?_
  obtain ⟨η, hη, η', hη', ne⟩ := (σ.sp1.link l.castSucc l.succ rfl ((Fin.succ_injective _).ne lt.ne')).exists_minor
  obtain ⟨f, rfl⟩ := Sh.exists_cls hη
  obtain ⟨f', rfl⟩ := Sh.exists_cls hη'
  choose D hD using fun f => Sh.exists_tw (l + 1) (residue a.R) f (x := σ.δ.map a.f) (a.stalk.etale.comp σ.stalk.etale)
  have k (f) : D f (lk a l S.zeta) = residue _ (lk a l _) ∧ D f (lk a l S.zeta') = residue _ (lk a l _) := (hD f).rat_zeta (BaseChange₃.hypU_of_full σ.large.toFull) (a := l.castSucc) (c := l.succ) (by simp) le_rfl
  have z := (of_ker a (ker_le a)).2.2 l lt
  refine pair_der (hD f).der (hD f').der (((le_fib a).1 le_rfl).2 _ _ (hD f)) (((le_fib a).1 le_rfl).2 _ _ (hD f')) ((residue_eq_zero_iff _).2 z.1) ((residue_eq_zero_iff _).2 z.2) ?_
  simp only [(k _).1, (k _).2, ← RingHom.map_mul, ← RingHom.map_sub]
  exact (((notMem_maximalIdeal (R := σ.B)).1 ne).map ((residue a.R).comp a.f)).ne_zero

theorem pair_first (h : σ.eis.Good 𝔤) {L L' : σ.B} {x y : σ.Λˣ} (e : σ.π L = x * σ.eis.L) (e' : σ.eis.L ∣ σ.π L' - y * σ.eis.L') : Common.IsPair (fib a (j + 1)) (a.f L) (a.f L') := by
  obtain ⟨g, hg⟩ : ∃ g : σ.Λ →+* _, g.comp σ.π = (residue a.R).comp a.f :=
    ⟨_, σ.π.liftOfSurjective_comp σ.onto ⟨(residue a.R).comp a.f, fun b m => (residue_eq_zero_iff _).2 (ker_le a (Ideal.mem_map_of_mem _ m))⟩⟩
  have ap (b) : residue a.R (a.f b) = g (σ.π b) := (RingHom.congr_fun hg b).symm
  have ke : ∀ b, g b = 0 ↔ b ∈ 𝔤 := σ.onto.forall.2 fun b => by rw [← ap, residue_eq_zero_iff]; exact SetLike.ext_iff.1 a.centre b
  have k (b : S.U₀) : ∃ D, ∃ h : Sheet.IsDer (residue a.R) D, fib a (j + 1) ≤ Sh.firstOrderComap h ⊥ ∧ ∀ r, D (a.f r) = g (σ.eis.der b (σ.π r)) := by
    obtain ⟨f, hf⟩ := Sh.exists_hom (BaseChange₃.hypU_of_full σ.large.toFull) b
    have t := Sh.spot_tw σ g hf
    rw [hg] at t
    obtain ⟨D, ⟨d, e⟩, -⟩ := Sheet.IsDer.extend a.stalk.etale t.der
    exact ⟨D, d, ((le_fib a).1 le_rfl).2 f D ⟨d, fun μ => (e _).trans (t.eq μ)⟩, e⟩
  choose D d le eq using k
  obtain ⟨b, b', ne⟩ := h.indep
  obtain ⟨r, e'⟩ := e'
  rw [sub_eq_iff_eq_add] at e'
  have z := (ke σ.eis.L).2 (h.le (Ideal.subset_span (by simp)))
  have z' := (ke σ.eis.L').2 (h.le (Ideal.subset_span (by simp)))
  refine pair_der (d b) (d b') (le b) (le b') (by rw [ap]; simp [e, z]) (by rw [ap]; simp [e', z, z']) ?_
  convert mul_ne_zero ((x * y).isUnit.map g).ne_zero (mt (ke _).1 ne) using 1
  simp only [eq, e, e', map_add, Derivation.leibniz, smul_eq_mul, RingHom.map_mul, RingHom.map_sub, z, z', Eis.dL, Units.val_mul]; ring

end ArtinAllFields.CyclicPatchedModules.SuccessiveStalks
