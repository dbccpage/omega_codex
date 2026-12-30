import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Blocks.Operations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.LocalBlocks₂
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
variable {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {B G : Type} [CommRing B]

theorem h_eq (i) : D.h i = D.κ * (D.b - i.val) := rfl

variable (D) in
theorem h_anti : StrictAnti D.h := fun i j l => mul_lt_mul_of_pos_left (by omega) (by exact_mod_cast D.κ_pos)

theorem exists_inertia (v : WildPrime D.K) : ∃ g : Dec v.1, g.1.1 ∈ v.1.place.I ∧ D.K.ε g.1 ≠ 1 := by
  obtain ⟨g, -, h⟩ := D.B.exists_place v.2
  obtain ⟨w, e⟩ := L.Blk.recip_surjective (K := D.𝒦 g) (Units.mk0 (algebraMap ℚ_[p] _ 2) (by simp))
  have n := L.Blk.algNorm_recip w
  rw [e, Units.val_mk0, Algebra.norm_algebraMap] at n
  have d : L.Blk.deg w.1 = 0 := by
    have two : ‖(2 : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff (n := 2).2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 (by have := D.B.seven_le; omega))
    have := congrArg norm n
    rw [norm_pow, two, one_pow, norm_mul, PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_units, one_mul, norm_zpow] at this
    exact (zpow_eq_one_iff_right₀ (norm_nonneg _) Padic.norm_p_lt_one.ne).1 this.symm
  refine ⟨⟨⟨D.B.dec g (L.Blk.weilToGalois w), D.dec_mem_K g (D.mem_𝒦.1 (L.Blk.weilToGalois w).2)⟩, show _ ∈ v.1.place.D from h ▸ D.B.mem_D.2 ⟨_, rfl⟩⟩, ?_, fun k => ?_⟩
  · show D.B.dec g _ ∈ _
    rw [← h]; exact D.B.dec_mem_I.2 ((L.Blk.exists_weil_iff _ 0).1 ⟨w.1, rfl, d⟩)
  · rw [d, show L.Blk.cyc w.1 = 1 from (D.B.eps_dec (g := g) (s := L.Blk.weilToGalois w)).symm.trans k] at n
    have : 2 ^ Module.finrank ℚ_[p] (D.𝒦 g) = 1 := Nat.cast_injective (R := ℚ_[p]) (by simpa using n)
    simp [Module.finrank_pos.ne'] at this

variable (O) in
include O in
theorem eps_inj {g : D.K.G} (ne : D.K.ε g ≠ 1) : Function.Injective fun h : ℤ => D.K.ε g ^ h := by
  refine injective_zpow_iff_not_isOfFinOrder.2 fun f => ne (Units.ext (sub_eq_zero.1 ?_))
  obtain ⟨n, pos, e⟩ := f.exists_pow_eq_one
  obtain ⟨a, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p (Fact.out : p.Prime).ne_one
  have q := PadicInt.prime_p (p := p)
  have d : (p : ℤ_[p]) ∣ (D.K.ε g).1 - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
    refine fun u => (u.map ((algebraMap O (ResidueField O)).comp (padicIntHom p O))).ne_zero ?_
    have := Rep.epow_eq_one (O := O) (B := ResidueField O) D.K ((residue_eq_zero_iff (p : O)).2 IsScal.p_mem) g 1
    simpa [epow, sub_eq_zero] using this
  have nu (x : ℤ_[p]ˣ) : ¬ (p : ℤ_[p]) ∣ x := fun h => q.not_unit (isUnit_of_dvd_unit h x.isUnit)
  have := (emultiplicity_pow_sub_pow_of_prime q (d.trans (sub_dvd_pow_sub_pow _ _ (p ^ a))) (nu (D.K.ε g ^ p ^ a)) (n := m)
    (by rwa [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff])).trans
    (emultiplicity_pow_prime_pow_sub_pow_prime_pow q ((Fact.out : p.Prime).odd_of_ne_two (by have := D.B.seven_le; omega)) d (nu _) a)
  rw [← pow_mul, ← Units.val_pow_eq_pow_val, e] at this
  exact by_contra fun h => emultiplicity_eq_top.1 (by simpa using this.symm) (FiniteMultiplicity.of_prime_left q h)

theorem padicInt_ringHom_injective₂ [IsDomain B] (f : ℤ_[p] →+* B) (h : (p : B) ≠ 0) : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a e => by_contra fun ne => by
  rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast] at e
  exact mul_ne_zero ((Units.isUnit _).map f).ne_zero (pow_ne_zero _ h) e

theorem blk_wt (v : DistinguishedWildPrimes D) (i : Fin D.N) : (RankInduction₂.blk D 0).wt v i = some ((if up v.1.1 then 1 else -1) * D.h i) :=
  Lo.blk_wt.2 ⟨⟨v.2, Nat.zero_le _, by rw [zero_add]; exact i.2⟩, by simp [h_eq]⟩

variable (E) in
def zp : ℤ_[p] →+* E.κ := ((algebraMap E.Λ _).comp (algebraMap O _)).comp (padicIntHom p O)

theorem zp_val_zpow (x : ℤ_[p]ˣ) (h : ℤ) : zp E (x ^ h).1 = zp E x.1 ^ h := map_zpow ((zp E).toMonoidHom.comp (Units.coeHom _)) x h

structure JetBlk (P : Blk D R) : Prop where
  one : ∀ v, P.c v 1 = 1
  mul : ∀ v g h, P.c v (g * h) = P.c v g * P.c v h
  δ_one : ∀ v i, P.δ v 1 i = 1
  δ_mul : ∀ v g h i, P.δ v (g * h) i = P.δ v g i * P.δ v h i
  wt : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) i, g.1.1 ∈ v.1.1.place.I → R.r (P.δ v (sg (up v.1.1) g) i) = zp E (D.K.ε g.1).1 ^ D.h i

def Cob (K : Ideal B) (c c' : G → Mat n B) : Prop :=
  ∃ Z : Mat n B, (∀ i j, Z i j ∈ K) ∧ ∀ g i j, j ≤ i → c' g i j = c g i j + (c g * Z - Z * c g) i j

theorem unit_mat {M : Mat n R} (h : M.map R.r = 1) : IsUnit M.det := Lat.unit_iff_r.2 (by simp [AlgHom.map_det, h])

variable (y : Tay E (𝔹 O D) R)

theorem tri_res (t : ordinaryBlockIdeal O D ≤ y.prime) : IsTri (((uB O D).map y.f).map R.r) := by
  have t := ((triangularBlockIdeal_le_ker_iff y.pt).1 t).2
  have k {a b} (h : y.pt a = b) : R.r (y.f a) = algebraMap _ _ b := h ▸ y.res a
  exact ⟨(k t.w).trans (map_zero _), fun v g i j o => (k (t.tri v g i j o)).trans (map_zero _), fun v g i => (k (t.diag v g i)).trans (y.res _).symm⟩

variable (l : IsLocalHom y.pt)
include l
theorem jet_ext {y' : Tay E _ R} (h : bk y.f = bk y'.f) : y = y' := RealPair.jet_ext l fun i => by rw [← bk_co_eq_apply_X, h, bk_co_eq_apply_X]

variable (bl : blks O D ≤ y.ker)
include bl

theorem exists_lat : ∃ (B : Subalgebra E.Λ R) (_ : IsCNL B) (Q : Blk D B), Module.Finite E.Λ B ∧ IsBlk O Q ∧ Q.map (residue _) = triv ∧ Q.map B.val = bk y.f := by
  obtain ⟨B, g, f, c, lg, e⟩ := y.exists_ring
  exact ⟨B, c, bk g, f, (blks_le_ker_iff_isBlk g).1 fun a m => Subtype.ext ((e a).trans (bl m)),
    small_iff.1 fun a u => Ser.X_mem a (lg.1 _ (bk_co_eq_apply_X g a ▸ u)), congrArg (Blk.map · (uB O D)) (funext e)⟩

theorem jet_blk : JetBlk ((uB O D).map y.f) := by
  obtain ⟨B, _, Q, -, h, s, e⟩ := exists_lat y l bl
  rw [← bk, ← e]
  have one (v) : Q.c v 1 = 1 := by
    have : (Q.c v 1).map (residue _) = 1 := congrArg (·.c v 1) s
    exact ((Matrix.isUnit_iff_isUnit_det (Q.c v 1)).2 (.of_map (residue _) _ (by simp [RingHom.map_det, this]))).mul_eq_left.1 (by rw [← h.mul v 1 1, one_mul])
  refine ⟨by simp [one], fun v g k => (congrArg B.val.mapMatrix (h.mul v g k)).trans (map_mul ..),
    fun v i => congrArg B.val ((h.chr v i).tors 1 one_tors), fun v g k i => congrArg B.val ((h.chr v i).mul g k), fun v g i I => ?_⟩
  rw [Blk.map_δ, h.wt v _ i _ (blk_wt v i) (by cases up v.1.1; exacts [inv_mem I, I]), ← zp_val_zpow, epow,
    show D.K.ε (sg (up v.1.1) g).1 ^ ((if up v.1.1 then 1 else -1) * D.h i) = D.K.ε g.1 ^ D.h i by cases up v.1.1 <;> simp [sg]]
  exact Lat.r_const _

theorem isBlockRepresentation_jet (v) : IsBlockRepresentation E.Λ ((bk y.f).c v) := by
  obtain ⟨B, _, Q, _, h, -, e⟩ := exists_lat y l bl
  exact ⟨(jet_blk y l bl).mul v, fun i k => e ▸ (Lat.cont_iff B).1 (h.cont v i k)⟩

theorem cont_lin (v) (φ : R →ₗ[E.κ] E.κ) (s i j) : IsCont E.Λ fun g => φ (sd s (((uB O D).map y.f).c v) g i j) :=
  (((isBlockRepresentation_jet y l bl v).sd s).cont i j).map (φ.restrictScalars E.Λ)

theorem exists_with {c : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Mat (2 * D.b) R} (k : ∀ v, IsBlockRepresentation E.Λ (c v)) (r : ∀ v g, (c v g).map R.r = ((bk y.f).c v g).map R.r) :
    ∃ x : Tay E (𝔹 O D) R, x.pt = y.pt ∧ blks O D ≤ x.ker ∧ bk x.f = { bk y.f with c := c } := by
  obtain ⟨M₀, f₀, m₀⟩ := y.fin
  choose M f m _ using fun a : DistinguishedWildPrimes D × Fin D.N × Fin D.N => (k a.1).cont a.2.1 a.2.2
  obtain ⟨x, ⟨pt, X⟩, -⟩ := Tay.existsUnique (R := R) y.pt (a := Blk.co { bk y.f with c := c })
    (fun a => by
      rw [← y.res, ← bk_co_eq_apply_X]
      obtain _ | _ | ⟨v, g, i, j⟩ := a
      exacts [rfl, rfl, by simpa [Blk.co] using congrFun₂ (r v g) i j])
    (((Submodule.fg_iSup M f).sup f₀).of_le (Submodule.span_le.2 (Set.range_subset_iff.2 (by
      rintro (_ | ⟨v, g, i⟩ | ⟨v, g, i, j⟩)
      · exact Submodule.mem_sup_right (m₀ _)
      · exact Submodule.mem_sup_right (M₀.sub_mem (m₀ _) (map_one y.f ▸ m₀ 1))
      · exact Submodule.sub_mem_sup (Submodule.mem_iSup_of_mem (v, i, j) (m (v, i, j) g)) (by simpa [Matrix.one_apply] using m₀ (if i = j then 1 else 0))))))
  have e : bk x.f = { bk y.f with c := c } := by
    simp only [← bk_co_eq_apply_X] at X
    exact Blk.ext (X .w) (funext₃ fun v g i => sub_left_injective (X (.δ v g i))) (by ext v g i j; exact sub_left_injective (X (.c v g i j)))
  obtain ⟨B, g, _, _, _, eg⟩ := have : IsLocalHom x.pt := pt ▸ l; x.exists_ring
  obtain ⟨B', _, Q, _, h, -, eQ⟩ := exists_lat y l bl
  have eδ (v a i) : ((bk g).δ v a i).1 = Q.δ v a i := (eg _).trans ((congrArg (·.δ v a i) e).trans (congrArg (·.δ v a i) eQ).symm)
  have ec (v a) : B.val.mapMatrix ((bk g).c v a) = c v a := by ext i j; exact (eg _).trans (congrArg (·.c v a i j) e)
  suffices IsBlk O (bk g) from ⟨x, pt, fun a m => (eg a).symm.trans (congrArg Subtype.val ((blks_le_ker_iff_isBlk g).2 this m)), e⟩
  generalize bk g = P at eδ ec
  refine ⟨fun v i => ⟨fun a b => Subtype.ext (by simp [eδ, (h.chr v i).mul]), (Lat.cont_iff B).2 (by simpa only [eδ] using (Lat.cont_iff B').1 (h.chr v i).cont),
    fun a t => Subtype.ext (by rw [eδ, (h.chr v i).tors a t]; rfl)⟩, fun v a i m w I => Subtype.ext (by rw [eδ, h.wt v a i m w I]; rfl),
    fun v a b => Matrix.map_injective Subtype.val_injective ?_, fun v i j => (Lat.cont_iff B).2 ?_⟩
  · show B.val.mapMatrix _ = B.val.mapMatrix _
    simp only [map_mul, ec, (k v).mul]
  · have := (k v).cont i j
    simp only [← ec] at this; exact this

theorem exists_conj {M : DistinguishedWildPrimes D → Mat (2 * D.b) R} (one : ∀ v, (M v).map R.r = 1) : ∃ x : Tay E (𝔹 O D) R, x.pt = y.pt ∧ blks O D ≤ x.ker ∧
    (bk x.f).w = (bk y.f).w ∧ (bk x.f).δ = (bk y.f).δ ∧ ∀ v g, (bk y.f).c v g * M v = M v * (bk x.f).c v g := by
  have k (v) (X : Mat (2 * D.b) R) := Matrix.mul_nonsing_inv_cancel_left _ X (unit_mat (one v))
  obtain ⟨x, pt, b, e⟩ := exists_with y l bl (c := fun v g => (M v)⁻¹ * ((bk y.f).c v g * M v))
    (fun v => ⟨fun a b => by simp only [(isBlockRepresentation_jet y l bl v).mul, mul_assoc, k], fun i j => by
      have sum {f : Fin D.N → Dec v.1.1 → R} (h : ∀ a, IsCont E.Λ (f a)) : IsCont E.Λ fun g => ∑ a, f a g :=
        Finset.sum_fn _ f ▸ Finset.sum_induction f (IsCont E.Λ) (fun _ _ a b => a.add b) (cont_const 0) fun a _ => h a
      exact sum fun a => (sum fun b => ((isBlockRepresentation_jet y l bl v).cont a b).map (.mulRight E.Λ (M v b j))).map (.mulLeft E.Λ ((M v)⁻¹ i a))⟩)
    fun v g => by
      have := congrArg R.r.mapMatrix (k v ((bk y.f).c v g * M v))
      rwa [map_mul _ (M v), map_mul _ _ (M v), show R.r.mapMatrix (M v) = 1 from one v, one_mul, mul_one] at this
  exact ⟨x, pt, b, by rw [e], by rw [e], fun v g => by rw [e]; exact (k ..).symm⟩

end ArtinAllFields.EF.LocalAtP.LocalBlocks₂
