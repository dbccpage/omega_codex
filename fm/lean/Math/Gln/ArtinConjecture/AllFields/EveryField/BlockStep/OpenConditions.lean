import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.DualEnd
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Product
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.SimpleZeros.SimpleAtPrime
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.SimpleZeros.NormVanishing
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.SimpleZeros.DeterminantPair
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open scoped Classical
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {𝔱 : ComplexChoices W D}
  {𝔶 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}

namespace OpenConditions
open RingHom (ker)
variable {S : D.K.Lev} {O B : Type} [CommRing O] [IsDomain O] [CommRing B] [IsDomain B] {𝔫 : Sh.Num D.K} {V : An.Block D 𝔫} {i : Fin (n + 1)} {s : 𝒰 W D.K n →+* B}
  {ψ : Fin (n + 1) → S.LevelClassGroup →* Bˣ}
omit [Algebra ℤ_[p] W]

theorem Spot.one (h : Spot V b i s ψ) (pos : 0 < n) {j : S.primes → Fin (n + 1)} (w : ∀ v, Wild v.1 → j v = i) (e : ∀ a ∈ S.U, fam (onH ψ) (fun v => {j v}) a = 1) (v) : j v = i :=
  have ⟨u, _⟩ := ClearPoints.exists_off (D := D) 1
  (Finset.mem_singleton.1 (h.all _ ⟨1, one_pos, by omega, fun _ => rfl⟩ e ⟨u, u.2.mem S⟩ v (Finset.mem_singleton.2 (w _ u.2).symm))).symm

theorem Spot.general [IsLocalRing B] [CharP B p] (h : Spot V b i s ψ) (pos : 0 < n) (hS : S.Large) {α} (ex : ∃ a ∈ S.U, S.kummerClass a = α) : ∃ a, (a ∈ S.U ∧ S.kummerClass a = α) ∧
    ∀ j : S.primes → Fin (n + 1), (∀ v, Wild v.1 → j v = i) → fam (onH ψ) (fun v => {j v}) a = 1 → ∀ v, j v = i := by
  let κ : S.U →* Multiplicative (D.K.G → ZMod p) := .mk' (fun a => .ofAdd (S.kummerClass a)) fun a b => BaseChange₃.kummerClass_mul_of_hypU (BaseChange₃.hypU_of_full hS.1) a.2 b.2
  obtain ⟨a, k, g⟩ := avoid p (fun j : {j : S.primes → Fin (n + 1) // ∃ a : S.U, fam (onH ψ) (fun v => {j v}) a ≠ 1} => (fam (onH ψ) fun v => {j.1 v}).comp S.U.subtype)
    (fun _ _ => h.nums.fam_small _ _) (·.2) (fun a => (κ a).toAdd = α) (fun a u e => by ext; simp [e]) (ex.elim fun a k => ⟨⟨a, k.1⟩, k.2⟩)
  exact ⟨a, ⟨a.2, k⟩, fun j w e => h.one pos w fun u m => not_not.1 fun ne => g ⟨j, ⟨u, m⟩, ne⟩ e⟩

theorem apart (pos : 0 < n) {z : Sh.Datum (n + 1) O S} {χ : Fin (n + 1) → S.H →* Bˣ} {σ : S.primes → Fin (n + 1) ↪ Fin (n + 1)} (w : ∀ v k, Wild v.1 → σ v k = k) (fix : ∀ v, σ v i = i)
    (sp : ∀ I a, fam z.δ I a = 1 → fam χ (fun v => (I v).map (σ v)) a = 1) {M} {𝔅 : Sh.Blk (n + 1) M 𝔫.K} (le : ∀ v, 𝔫.pl v 0 ∈ 𝔅.V → Wild v)
    (h : ∀ I : S.Fam (n + 1), S.IsFamily I → (∀ a ∈ S.U, 𝔫.IsUnitAt 𝔅.V a → fam χ (fun v => (I v).filter fun k => ¬ 𝔅.Has (𝔫.pl v 0) k.1) a = 1) → ∀ u v, i ∈ I u → i ∈ I v) :
    BlockStep₂.Apart 𝔫 (z.map (algebraMap O (FractionRing O))) 𝔅 i := fun I card ⟨u, v, a, b⟩ => not_not.1 fun no => b <| by
  have m (v) : i ∈ (I v).map (σ v) ↔ i ∈ I v := by rw [← Finset.mem_map' (σ v) (s := I v), fix]
  refine (m v).1 (h (fun v => (I v).map (σ v)) (card.elim (fun c => ⟨1, one_pos, by omega, by simp [c]⟩) fun c => ⟨n, pos, by omega, by simp [c]⟩) (fun a u un => ?_) u v ((m u).2 a))
  refine .trans (congrArg (fam χ · a) (funext fun v => ?_)) (sp (fun v => (I v).filter fun k => ¬ 𝔅.Has (𝔫.pl v 0) k.1) a (Units.ext (IsFractionRing.injective O (FractionRing O) ?_)))
  · refine Finset.filter_map.trans (congrArg _ (Finset.filter_congr fun k _ => ?_))
    by_cases c : 𝔫.pl v 0 ∈ 𝔅.V
    exacts [by simp only [Function.comp, w v k (le _ c)], iff_of_true (c ·.1) (c ·.1)]
  simp only [fam_eq, Finset.mem_filter, Units.coe_prod, map_prod, Units.val_one, map_one]
  exact not_not.1 fun ne => no ⟨a, u, un, (sub_ne_zero.2 ne).isUnit⟩

theorem rel_le : rel₀ W n S ≤ hecke ((zer D b {C.edge}).all W n S) := fun r m => by
  rw [Ideal.mem_comap, ← C.data₃_comp.1]; exact ends_le (Ideal.mem_sup_right (Ideal.mem_map_of_mem (C.in₀ W D.K) m))

theorem hecke_sum {𝔰 : Ideal (𝒰 W D.K n)} (t : tIdeal W D n {C.edge} ≤ 𝔰) {r} (m : data W D.K n r ∈ sum C 𝔰) : data W D.K n r ∈ 𝔰 := by
  rw [← C.data₃_comp.1] at m ⊢; exact (𝔰.sub_mem_iff_right m).1 (t (sumMap_sub_mem_tIdeal.2.2 _))

theorem Spot.pair [IsLocalRing B] [CharP B p] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] (h : Spot V b (sh C.c' (0 : Fin 1)) s ψ) (e : C.k' = 0) (t : ∀ j, s ((uS W D.K n).t j) = 0)
    {g : 𝒰 W D.K n →+* O} [IsLocalHom g] (l : (zer D b {C.edge}).all W n S ≤ ker g) (le : ker g ≤ sum C (ker s)) (hp : (p : 𝒰 W D.K n) ∈ ker g)
    {ρ : ArtinSoluble.MatRep D.K.G (Fin (C.k + 1)) O} {χ : D.K.G →* Oˣ} (hρ : ∀ a, ρ a = (((uS W D.K n).sub C.c C.k).mat a).map g) (hχ : ∀ a, χ a = g (((uS W D.K n).sub C.c' 0).mat a 0 0)) :
    letI ρ' := bif C.first then ρ else MC.dualRep ρ
    letI χ' := bif C.first then χ else χ⁻¹
    χ (S.out 1) = 1 ∧ BlockStep₂.IsPair S ρ' χ' ∧ (∃ a, BlockStep₂.IsReg S ρ' χ' a) ∧ ∀ a i k, g (quot W C a i k) = (χ' a)⁻¹.1 * ρ' a i k := by
  have : CharP O p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast g p).symm.trans hp)
  have m := map_sumMap (O := W) (D := D) (C := C)
  obtain ⟨pair, reg⟩ := OpenConditions.pair l e rfl (s := s.comp (sumMap W D C).toRingHom) le
    (fun j => (congrArg (fun P => s (P.t j)) m).trans (by simp only [sumSol, apply_ite s, t, map_zero, ite_self])) h.small
    (fun i a => (congrArg (fun P => s ((P.x a).y i i)) m).trans ((congrArg s (if_neg fun ⟨_, _, k⟩ => by omega)).trans (h.val i a))) h.ne hρ hχ
  obtain ⟨a, ε, inj⟩ := h.reg
  refine ⟨pair.level _ ((congrArg (BlockStep₂.ClassGroupModTorsion.mk S) (S.toCl_out 1)).trans (map_one _)), ?_⟩
  unfold quot
  cases C.first <;> simp only [cond_true, cond_false, Matrix.smul_apply, smul_eq_mul, map_mul, ← hχ]
  exacts [⟨pair_dual pair, ⟨_, reg_dual (reg a ε inj)⟩, fun a i k => congrArg ((χ a).1 * ·) (congrFun₂ (hρ a⁻¹) k i).symm⟩, ⟨pair, ⟨a, reg a ε inj⟩, fun a i k => by rw [map_inv, hρ]; rfl⟩]

theorem Cover.point {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] [IsLocalRing O] {o : R →+* R'} {P : LevelHeckeData S n R} {δ} (h : Cover o P δ) (f : R' →+* O)
    (d : R →+* O) [IsLocalHom d] (e : f.comp o = d) : Nums (P.map d) (mp f δ) := by
  subst e
  have : IsLocalHom f := ((local_hom_TFAE f).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' o h.fin.to_isIntegral _ (by
    rw [Ideal.comap_comap, maximalIdeal_comap]; infer_instance)))
  exact h.nums.map f

theorem δ_eq {𝔣 : Frame W n S} (ν : NumberedSplittingAlgebra 𝔣) (f : OO ν.Λ →+* O) : (ν.y.st.map (f.comp (Sh.lim _))).δ = mp f (mp (Fr.const _) ν.y.δ) :=
  funext fun _ => MonoidHom.ext fun _ => Units.ext (congrArg f (NumberedRoots.lim_const _))

theorem index (e : C.k' = 0) : 0 < n ∧ (sh (n := n) C.c' (0 : Fin 1)).1 = C.c' ∧ (bif C.first then .last n else 0) = sh (n := n) C.c' (0 : Fin 1) := by
  have := DirectSums.spec C
  have v : (sh (n := n) C.c' (0 : Fin 1)).1 = C.c' := Summands₂.sh_val (k := 0) (by omega) 0
  refine ⟨by omega, v, Fin.ext (.trans ?_ v.symm)⟩
  have := C.sum
  unfold Cut.c'; cases C.first <;> simp; omega

end OpenConditions

open OpenConditions in open scoped ArtinAllFields.EF.RankInduction₂.Fr in
theorem at_clear (e : C.k' = 0) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) : ∀ᶠ S in high A, ∀ (ν : NumberedSplittingAlgebra (𝔱.fr n S)) 𝔰 𝔵,
    Btw ((zeroSetCondition D (C.c + b) .univ).diag.all (OO W) n S) 𝔰 𝔶 →
    (∀ v I J, SameOn 𝔰 v {g | g.1 ∈ v.1.place.I ∧ D.K.ε g = 1} I J → ∀ i : Fin (n + 1), i.1 = C.c' → (i ∈ I ↔ i ∈ J)) ∨ Clear (C.c + b) 𝔶 S 𝔰 →
    Btw (sums (OO W) C (C.c + b) S) 𝔵 (sum C 𝔰) → Easy C S 𝔵 ∨ Simple C S 𝔵 → ∃ t, C.in₀ (OO W) D.K ((𝔱.fr n S).ι t) ∈ ends₃ (OO W) C S ∧
    ∀ (O : Type) [CommRing O] [IsDomain O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] (g : 𝒰 (OO W) D.K n →+* O) [IsLocalHom g] (f : OO ν.Λ →+* O)
      (ρ : ArtinSoluble.MatRep D.K.G (Fin (C.k + 1)) O) (χ : D.K.G →* Oˣ), RingHom.ker g = 𝔵 → (∀ a, f (ν.oo a) = g (data (OO W) D.K n ((𝔱.fr n S).ι a))) →
      (∀ a, ρ a = (((uS (OO W) D.K n).sub C.c C.k).mat a).map g) → (∀ a, χ a = g (((uS (OO W) D.K n).sub C.c' 0).mat a 0 0)) →
      let i : Fin (n + 1) := bif C.first then .last n else 0
      let z := ν.y.st.map (f.comp (Sh.lim _))
      let ρ' := bif C.first then ρ else MC.dualRep ρ
      let χ' := bif C.first then χ else χ⁻¹
      (∀ a, z.δ i a = χ (S.out (S.art a))) → z.disc ≠ 0 ∧ (∀ a ∈ S.U, ∏ j, z.δ j a = 1) ∧
        (∀ M (B : Sh.Blk (n + 1) M _), B.V = ∅ → BlockStep₂.Apart 𝔱.𝔫 (z.map (algebraMap O (FractionRing O))) B i) ∧
        (b + 2 * D.b ≤ C.k → ∀ h : C.c + b + D.N ≤ n + 1, BlockStep₂.Apart 𝔱.𝔫 (z.map (algebraMap O (FractionRing O))) (block 𝔱 h) i) ∧
        BlockStep₂.IsPair S ρ' χ' ∧ (∃ a, BlockStep₂.IsReg S ρ' χ' a) ∧ ∀ (L : Type) [Field L] (x : OO ν.Λ →+* L), RingHom.ker x ≤ RingHom.ker f → Easy C S 𝔵 ∨ x (ν.oo t) = 0 →
          BlockStep₂.Simple S ρ' χ' {a | (ν.y.st.map (x.comp (Sh.lim _))).δ i a = 1} := by
  obtain ⟨pos, iv, ie⟩ := index e
  filter_upwards [OpenConditions.exists_spot 𝔱.V y'.1 (C.c + b) (sh C.c' (0 : Fin 1)), far_isLevel.filter_mono high_le, show ∀ᶠ S in high A, S.Large from mem_inf_of_right (mem_principal_self _)]
    with S spot ⟨_, dp⟩ hS ν 𝔰 𝔵 hs alt hx es
  obtain ⟨B, _, _, _, _, s, ψ, lo, rfl, h⟩ := spot 𝔰 hs (alt.imp_left fun h v I J s => h v I J s _ iv)
  have l := zero_condition_all_le_sums.trans hx.ge
  obtain ⟨α, ex, simple⟩ := simple_at e hS hx.prime l es
  obtain ⟨a, ⟨u, kum⟩, gen⟩ := h.general pos hS ex
  have cov := cover ν dp
  obtain ⟨t, dies, zero⟩ := cov.exists_norm (sh C.c' (0 : Fin 1)) a
  obtain ⟨m, mem⟩ := mem_ends e dp u dies
  refine ⟨t ^ m, by rwa [map_pow, map_pow], fun O _ _ _ _ g lg f ρ χ k ov hρ hχ => ?_⟩
  dsimp only
  rw [ie]
  intro glob
  have under {r} (m : data (OO W) D.K n r ∈ 𝔵) : s (data _ _ n r) = 0 := hecke_sum ((edge_le (by trivial)).trans hs.ge) (hx.le m)
  have := Sh.SolutionCorrespondence.local_ι (𝔱.fr n S)
  have := EndLemmas.local_comp s lo (data (OO W) D.K n)
  have := EndLemmas.local_comp g lg (data (OO W) D.K n)
  have nb := h.nums
  rw [← univ_map (𝔣 := 𝔱.fr n S) (s.comp (data (OO W) D.K n).toRingHom) fun _ m => under (l (rel_le m))] at nb
  obtain ⟨one, pair, reg, q⟩ := h.pair e (fun j => hs.ge (VersalLevel.eqn_mem (.zero j trivial))) (l.trans k.ge) (k.le.trans hx.le) (k.ge (es.elim (·.1) (·.1))) hρ hχ
  obtain ⟨inj, σ, w, sp'⟩ := cov.special nb h.sep f fun r z => under (k.le ((ov r).symm.trans z))
  have ez := δ_eq ν f
  generalize ν.y.st.map (f.comp (Sh.lim ν.Λ)) = z at ez glob ⊢
  have sp I a (e : fam z.δ I a = 1) := sp' I a (by rw [← fam_mp, ← ez, e]; rfl)
  have fix := h.one pos (j := fun v => σ v (sh C.c' (0 : Fin 1))) (w · _) fun a u => sp (fun _ => {_}) a (by rw [fam_const, glob, S.mem_U.1 u, one])
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 fun i m => sub_ne_zero.2 (by rw [ez]; exact (inj v).ne (Finset.mem_offDiag.1 m).2.2),
    fun a => central (l.trans k.ge) dp ?_, fun M 𝔅 v => apart pos w fix sp (by simp [v]) fun I f o => h.all I f fun a u => ?_,
    fun hb le => apart pos w fix sp (fun _ m => ClearPoints.wild_of_V (mem_V 𝔱.V m)) (h.blk ?_ fun _ => le), pair, reg,
    fun L _ x le c => simple O g _ _ k pair q _ (c.imp_right fun c => ⟨a, u, kum, ?_⟩)⟩
  · rw [ez, ← univ_map (𝔣 := 𝔱.fr n S) (g.comp (data (OO W) D.K n).toRingHom) fun _ m => k.ge (l (rel_le m))]
    exact cov.point f _ (RingHom.ext ov)
  · simpa [Sh.Blk.Has, v] using o a u (by simp [Sh.Num.IsUnitAt, v])
  · have := DirectSums.spec C
    have : D.N = 2 * D.b + 1 := rfl
    omega
  obtain ⟨j, wj, o⟩ := zero _ (RingHom.ker_isPrime x) ((RingHom.ker_isPrime x).mem_of_pow_mem m (by rwa [← map_pow]))
  obtain rfl : j = fun _ => sh C.c' (0 : Fin 1) := funext fun v => (σ v).injective ((gen (fun v => σ v (j v)) (fun v a => (w v _ a).trans (wj v a))
    (sp' (fun v => {j v}) a (((RingHom.sub_mem_ker_iff f).1 (le o)).trans f.map_one)) v).trans (fix v).symm)
  rw [RingHom.sub_mem_ker_iff, x.map_one, fam_const] at o
  rw [δ_eq]; exact Units.ext o

end ArtinAllFields.EF.RankInduction₂.Purity₃
