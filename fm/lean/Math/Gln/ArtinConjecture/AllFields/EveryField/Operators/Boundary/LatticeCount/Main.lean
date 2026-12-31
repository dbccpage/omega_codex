import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LatticeCount.PeriodAtPoint
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LatticeCount.HaarIntegral
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LatticeCount.LeviVertices
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.ParabolicPushforward
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.Main
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Bd.LatticeCount
open Matrix Ch ArtinAllFields.Cx Lc Topology ArtinAllFields.Bd.LatticeCount₂
open Kron (IsTest IsDist kuhn)
attribute [-simp] coe_units_inv
section
variable {R A B Y Z Q W : Type} [CommRing R] [AddCommGroup W] [Module R W] [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B]

theorem lin_integ {O} {V : Submodule R (Z → W)} {L : (Z → W) → Q → W} (l : LinOn V L) {μ : Set Y → R} (d : IsDist O μ) {F : Y → Z → W} (s : IsSch O F)
    (m : ∀ y, F y ∈ V) (q) : L (fun a => integ μ (F · a)) q = integ μ fun y => L (F y) q := by
  have t : IsSch O fun y => (⟨F y, m y⟩ : V) := s.of_le (.desc _ Subtype.val s.1 Subtype.val_injective) fun _ e => Subtype.ext e
  exact (congrArg (L · q) (funext fun a => integ_map d t (.proj a ∘ₗ V.subtype))).trans (integ_map d t (.proj q ∘ₗ l.lm)).symm

variable {O : Set A} {F : A × B → W} {μ : A → Set B → R} (d : ∀ a, IsDist .univ (μ a)) (sm : ∀ U, IsTest .univ U → IsLocallyConstant (μ · U))
include d sm

theorem isSch_integ_of_isSch_preimage_fst (h : IsSch (Prod.fst ⁻¹' O) F) : IsSch O fun a => integ (μ a) fun b => F (a, b) := by
  have k := isSchwartz_integral d sm (h.mono (Set.subset_univ _))
  refine ⟨k.1, k.2, Function.support_subset_iff'.2 fun a n => ?_⟩
  simp only [fun b => Function.support_subset_iff'.1 h.3 (a, b) n, integ_zero (d a).empty]

theorem fubini_on {ν : Set A → R} (dν : IsDist O ν) (h : IsSch (Prod.fst ⁻¹' O) F) :
    integ (fun U => integ ν fun a => μ a (Prod.mk a ⁻¹' U)) F = integ ν fun a => integ (μ a) fun b => F (a, b) := by
  have s (w : W) (ne : w ≠ 0) : IsSch O fun a => μ a (Prod.mk a ⁻¹' (F ⁻¹' {w})) := by
    convert isSch_integ_of_isSch_preimage_fst d sm (IsSch.ite (h.fibre ne) (1 : R)) using 2 with a
    exact ((integ_ite (d a).empty _ (1 : R)).trans (mul_one _)).symm
  have e (a) := integ_eq_sum (f := fun b => F (a, b)) (d a).empty (s := h.finite.toFinset) fun _ => h.finite.mem_toFinset.2 ⟨_, rfl⟩
  simp only [e]
  rw [h.integ_eq (by simp only [Set.preimage_empty, (d _).empty, integ_zero dν.empty]), integ_sum dν fun w _ => ?_]
  · refine Finset.sum_congr rfl fun w _ => ?_
    by_cases z : w = 0
    · simp only [z, smul_zero, integ_zero dν.empty]
    · exact (integ_map dν (s w z) (.toSpanSingleton R W w)).symm
  by_cases z : w = 0
  · simpa only [z, smul_zero] using IsSch.zero
  · exact (s w z).comp (· • w) (zero_smul ..)

end

variable {p n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S : Set (Pl K)} {𝒮 𝒮' : Submodule R (LA n n' K → W)} {A A' : Set (Pos K)} {χ : Kˣ →* R} {la : (Af K)ˣ → R} {cL : LeviKernel n n' K R} {f : LeviFamily n n' K}
  {t₀ : Fin (2 * (deg K * (n * n'))) → Fin n × Fin n' → K}
  {T : List (GeneralLinearOver K (n + n') × GeneralLinearOver K (n + n')) → LeviMatrix₃ n n' K → Set (Fin n × Fin n' → Af K) → R}

theorem dim_succ : dimX K (n + n') = dimX K n + dimX K n' + 2 * (deg K * (n * n')) := by simp only [dimX, deg]; ring

theorem det_blockMat₂ (y : LeviMatrix₃ n n' K) (z) : (blockMat X b y z).det = y.1.det * y.2.det := ArtinSoluble.Z.K.Ad.ev_ext fun v => by
  have o {I J : Type} {T : Set (Pl K)} (h : v ∉ T) (M : Matrix I J (Af K)) : (idem T • M).map (ev v) = 0 := Matrix.ext (by simp [ArtinSoluble.Z.K.Ad.ev_idem, h])
  rw [blockMat_eq_fromBlocks, blk, det_reindexAlgEquiv, map_mul]
  simp only [RingHom.map_det, RingHom.mapMatrix_apply, fromBlocks_map]
  by_cases h : v ∈ cols X b
  · rw [o (Set.notMem_compl_iff.2 h), det_fromBlocks_zero₂₁]
  · rw [o h, det_fromBlocks_zero₁₂]

theorem assemble {M N P Q : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N] [AddCommGroup P] [Module R P] [DifferentialGrading P]
    [AddCommGroup Q] [Module R Q] [DifferentialGrading Q] {e : ℤ} {u : R} {L L' : M →ₗ[R] P} {m : P →ₗ[R] Q} {c : Q →ₗ[R] N}
    {l : N →ₗ[R] Q} {t : M →ₗ[R] N} {z : M →ₗ[R] M} (H : Htpy R e L ⇑(u • L')) (hm : IsHom 0 m) (hc : IsHom (-e) c)
    (e₁ : m ∘ₗ L' = l ∘ₗ t) (e₂ : t ∘ₗ z = (c ∘ₗ m) ∘ₗ L) : Htpy R 0 (t ∘ z) (⇑(u • c ∘ₗ l) ∘ t) := by
  refine (((H.left hm).left hc).cast (by simp)).congr fun x => ?_
  simp only [LinearMap.ext_iff, LinearMap.comp_apply] at e₁ e₂
  simp [e₁, e₂]

theorem mid_ext {M : Type} [AddCommGroup M] [Module R M] {F G : (mid X S b 𝒮 A).Ch →ₗ[R] M}
    (h : ∀ s, Shares s (endSub n n' K b) → ∀ k ∈ 𝒮, ∀ g, infl X S b k g ∈ (mid X S b 𝒮 A).sub s → infl X S b k g ≠ 0 →
      F (Sys.of _ s (infl X S b k g)) = G (Sys.of _ s (infl X S b k g))) : F = G := Sys.hom_ext fun s _ f m => by
  have L := (mid X S b 𝒮 A).isCo_of.lin s
  specialize h s
  rw [mid_sub] at m L h
  split_ifs at m L h with sh
  swap; · simp [show f = 0 from m]
  induction m using Submodule.span_induction with
  | zero => simp
  | add x y a c i j => simp only [L.add x a y c, map_add, i, j]
  | smul r x a i => simp only [L.smul r x a, map_smul, i]
  | mem x a =>
    by_cases z : x = 0
    · simp [z]
    obtain ⟨k, hk, g, rfl⟩ := id a
    exact h sh k hk g (Submodule.subset_span a) z

variable (X b S 𝒮 𝒮' A A' χ la cL t₀ T) in
structure Data : Prop where
  tr : IsRadTrace X b t₀ T
  cls : IsTwFn S χ la
  dist : ∀ s, IsDist (invOn n S ×ˢ invOn n' S) (cL s)
  ker : (parSite n n' X S b χ).IsCochain (inflKer X b T cL)
  isPar : IsPar X S A' (mid X S b 𝒮 A)
  pull : ∃ mv, (parFib n n' K b).IsPull (X.latAct.comp (par _).subtype) X.good (mid X S b 𝒮 A) (parabolicCorrespondence X b S χ (mid X S b 𝒮 A)) mv (parKer X b S la)
    (X.zetaLattice S (cong p K _))
  map : (mid X S b 𝒮 A).IsMap (lev X 𝒮' A) (ql b) (leviVertex b) (count R X S b)
  lin : LinOn (midCoef X S b 𝒮) (count R X S b)
  unr : ∀ k ∈ 𝒮, Md.IsUnr p S k
  unr' : ∀ k ∈ 𝒮', Md.IsUnr p S k

variable (h : Data X b S 𝒮 𝒮' A A' χ la cL t₀ T) {r : List (FibreVertex₂ K (n + n') × SubspaceFlagVertex K (n + n'))} {x : Pt (n + n') (n + n') K → W}
include h

theorem Data.count_push (hx : x ∈ schwartzTensorOn (invOn _ S) (midCoef X S b 𝒮)) (m) : count R X S b (push (inflKer X b T cL) r x) m =
    integ (cL (((r.take (r.length - 2 * (deg K * (n * n')))).map pairUp).map (leviKernelPair b))) fun y => count R X S b
      (fun a => integ (T (((r.drop (r.length - (2 * (deg K * (n * n')) + 1))).map pairUp).map Vx.g) y) fun z => x (a, blockMat X b y z)) m := by
  obtain ⟨s, k⟩ := Tr.mem_testsOn_iff_isSch.1 hx
  have s' : IsSch (Prod.fst ⁻¹' invOn n S ×ˢ invOn n' S) fun (y : LeviMatrix₃ n n' K × _) a => x (a, blockMat X b y.1 y.2) :=
    (s.precomp (Md.isClosedEmbedding_blockMat (X := X) (b := b))).mono fun y m => by simpa [invOn, det_blockMat₂, forall_and] using m
  replace s := s'.mono (Set.subset_univ _)
  rw [List.map_take (f := pairUp), List.map_drop (f := pairUp), ← r.length_map pairUp]
  generalize ht : List.map Vx.g (List.drop _ (r.map pairUp)) = t
  have e (y) : (fun a => integ (T t y) fun z => x (a, blockMat X b y z)) = integ (T t y) fun z a => x (a, blockMat X b y z) :=
    funext fun a => integ_map (h.tr.dist t y) (isSchwartz_slice₂ s y) (LinearMap.proj a)
  simp only [e]
  rw [← lin_integ h.lin (h.dist _) (isSch_integ_of_isSch_preimage_fst (h.tr.dist t) (h.tr.smooth t) s') fun y => integ_mem (h.tr.dist t y).empty (isSchwartz_slice₂ s y) fun _ => k _]
  refine congrArg (count R X S b · m) (funext fun a => ?_)
  simp only [← e]
  rw [← fubini_on (h.tr.dist t) (h.tr.smooth t) (h.dist _) (s'.comp (· a) rfl), ← ht]
  rfl

variable {Φ : Sys R ((GeneralLinearOver K n × GeneralLinearOver K n') × GeneralLinearOver K n × GeneralLinearOver K n') ((FibreVertex₂ K n × FibreVertex₂ K n') × SubspaceFlagVertex K n × SubspaceFlagVertex K n') (LA n n' K × LeviMatrix₃ n n' K → W)}
  {μ : (LA n n' K → W) → (LA n n' K → R) →ₗ[R] LA n n' K × LeviMatrix₃ n n' K → W}
  (P : Sys.IsPairing ((scL n n' X S).sys (leviFib n n' K) (lev X 𝒮' A)) (lev X 𝒮' A) Φ μ)
  (hμ : ∀ k ∈ 𝒮', ∀ ψ z, μ k ψ z = ψ (ZetaPairing.pt S (z.1.1, z.2.1), ZetaPairing.pt S (z.1.2, z.2.2)) • leviKer X S (fun x y => (eps p .univ R x⁻¹ : R) ^ n' * la (x * y)) k z)
  {C : List ((FibreVertex₂ K n × FibreVertex₂ K n') × SubspaceFlagVertex K n × SubspaceFlagVertex K n') → (LA n n' K × LeviMatrix₃ n n' K → W) → LA n n' K → W}
  (eC : ∀ r k a, C r k a = integ (cL (r.map leviPair)) fun y => k (a, y)) (hC : Φ.IsCocycle (lev X 𝒮' A) Prod.fst leviForget (dimX K n + dimX K n') C)
include P hμ eC hC

theorem Data.term (vf : (leviFib n n' K).Valid) {s u t k g} (hk : k ∈ 𝒮) (sh : Shares s (endSub n n' K b)) (hb : infl X S b k g ∈ (mid X S b 𝒮 A).sub s) (hu : u ⊆ s) (o : Ch.Pl.SimplexLiesOnProduct t s r)
    (ok : (parFib n n' K b).ok t) :
    (mid X S b 𝒮 A).map (lev X 𝒮' A) (leviVertex b) (count R X S b) (cup (dimX K (n + n')) (fun r => Sys.of _ (r.map Cx.forget)) (parPush X b S (inflKer X b T cL)) r
      (Ch.Pl.coef (parFund n n' X b) (X.zetaLattice S (cong p K _)) (parKer X b S la (infl X S b k g)) u t)) =
    (Φ.cap (lev X 𝒮' A) leviForget (dimX K n + dimX K n') C
      ((Φ.overBase (leviFib n n' K) (mid X S b 𝒮 A).act (ql b) (leviVertex b)).map Φ (Prod.map id (leviVertex b)) id
        (cup (2 * (deg K * (n * n'))) (fun r ψ => Sys.of _ (r.map (Prod.map (leviFlagPair b) id)) (μ (count R X S b (infl X S b k g)) ψ))
          (fun r => sol X b T ((r.map pairUp).map Vx.g)) r (Ch.Pl.coef (parFund n n' X b) (parabolicLattice₂ X b S) (fun _ => (1 : R)) u t)))) := by
  obtain ⟨mv, pl⟩ := h.pull
  have V := h.isPar.valid
  have hf : (parFib n n' K b).IsFam _ _ _ (parFund n n' X b) := (Sol.isFund_par X b).toIsFam
  obtain ⟨P', M⟩ := P.comap h.map V (Scal.valid _ vf V)
  have p₀ := isPull_parabolicScalars X S V rfl
  have hx := (Ch.Pl.coef_sub pl hf hb hu o).1
  have hψ := (Ch.Pl.coef_sub p₀ hf (b := (1 : R)) (Scal.mem_base.2 (by simp)) hu o).1
  have ov {i} (m : i ∈ r) := o.2.2 (List.mem_map_of_mem m)
  have lab {i} (m : i ∈ r) := ok.2 _ (o.2.1 (List.mem_map_of_mem m))
  have m₀ := (cap_step (isCocycle_sol S (Ψ := mid X S b 𝒮 A) rfl h.tr h.isPar.nil h.isPar.lev.wild).1 p₀.valid P'.scalar fun _ => hψ).2
  obtain ⟨e₁, m₁⟩ := map_step M fun ne => P'.sub hb ne (List.forall_mem_map.2 fun i m => ov (i := i) (List.mem_of_mem_take m)) (m₀ ne)
  obtain ⟨e₂, m₂⟩ := cap_step hC.1 P.valid P.base m₁
  simp only [cup]
  rw [e₁, e₂, (map_step h.map (cap_step (h.isPar.isCap h.ker) pl.valid V fun _ => hx).2).1]
  clear e₁ e₂ m₀ m₁ m₂
  obtain ⟨l₁, l₂, l₃⟩ := faces_assoc r (dim_succ (n := n) (n' := n') (K := K))
  simp only [List.length_map, ← List.map_take, ← List.map_drop, l₁, id]
  refine congrArg₂ _ ?_ (funext fun m => ?_)
  · simp only [List.map_map]; exact List.map_congr_left fun i m => levi_forget (lab (List.mem_of_mem_take m)) _ _
  obtain ⟨x, mx, ex⟩ : ∃ x ∈ schwartzTensorOn (invOn _ S) (midCoef X S b 𝒮), onTri R X b x = _ := (Md.mem_parabolicCorrespondence_sub_iff.1 hx).elim
    (fun e => ⟨0, zero_mem _, (onTri R X b).map_zero.trans e.symm⟩) fun e => by
      have := e.2; rwa [mid_sub, if_pos (by simp [Shares])] at this
  have hc : count R X S b (infl X S b k g) ∈ 𝒮' := h.map.sub s (List.ne_nil_of_mem (ov (List.head_mem o.1))) _ hb
  have pr : Shares (r.map pairUp) (endSub n n' K b, endSub n n' K b) :=
    List.forall_mem_map.2 fun i m => ⟨by simpa only [dim_end] using lab m, .inr (.inr (sh _ (ov m)))⟩
  rw [← ex, Md.parPush_onTri h.ker (Md.shares_sub pr (List.drop_subset _ _)) mx, h.count_push mx, l₂, l₃, eC]
  refine congrArg₂ (fun s => integ (cL s)) ?_ (funext fun y => ?_)
  · simp only [List.map_map]
    exact List.map_congr_left fun i m => have m := List.mem_of_mem_take (List.mem_of_mem_drop m); levi_pair (lab m) (sh _ (ov m))
  rw [hμ _ hc]
  refine count_zetaKernel (φ := fun z => (parFund n n' X b (u.map (X.zetaLattice S (cong p K _) · z)) t : R)) h.isPar.lev h.cls (h.unr k hk) h.tr (isSchwartz_of_mem_sub hψ)
    (fun x a Y c d => by simp only [zetaLattice_eq_parabolicLattice X S c d, Ch.Pl.coef, zsmul_one]) (fun v hv a => funext fun z => ?_) (fun a z => ?_) (h.unr' _ hc) (fun m₀ e => ?_) _
  · exact LinearMap.eqOn_span (f := LinearMap.proj (a * part Sᶜ v)) (g := LinearMap.proj a) (by rintro _ ⟨k, -, g, rfl⟩; exact Md.infl_right hv)
      ((Tr.mem_testsOn_iff_isSch.1 mx).2 (blockMat X b y z))
  · simpa only [Ch.Pl.coef, parKer, Md.onTri_apply, if_pos (Md.blockMat_mem _ _), Int.cast_smul_eq_zsmul] using congrFun ex (a, blockMat X b y z)
  have a := pt_on (x := m₀.1) (a := m.1) (y := y.1) (S := S) (congrArg Prod.fst e)
  have c := pt_on (x := m₀.2) (a := m.2) (y := y.2) (S := S) (congrArg Prod.snd e)
  exact ⟨Prod.ext a.1 c.1, Prod.ext a.2 c.2⟩

theorem Data.htpy (hf : IsLFund X f) (u : R)
    (cl : ∀ j, ∃ y, (parFib n n' K b).cls (parFund n n' X b) (parabolicLattice₂ X b S j) (cup (2 * (deg K * (n * n'))) (fun t => (bigSys R (scL n n' X S) (leviFib n n' K)).of (t.map (leviFlagPair b)))
        fun t => sol X b T ((t.map Vx.g).map (·, j.g))) (fun _ => 1) =
      u • (leviFib n n' K).cls f (scL n n' X S).lat (bigSys R (scL n n' X S) (leviFib n n' K)).of 1 + d y) :
    Htpy R 0 ((mid X S b 𝒮 A).map (lev X 𝒮' A) (leviVertex b) (count R X S b) ∘ parZeta X S b (inflKer X b T cL) la _)
      (⇑(u • Φ.cap (lev X 𝒮' A) leviForget (dimX K n + dimX K n') C ∘ₗ Sys.pairing ((scL n n' X S).sys (leviFib n n' K) (lev X 𝒮' A)) (lev X 𝒮' A) Φ μ
        ((scL n n' X S).lift _ _ (dimX K n + dimX K n') f (Prod.map Vx.g Vx.g) · 1)) ∘ (mid X S b 𝒮 A).map (lev X 𝒮' A) (leviVertex b) (count R X S b)) := by
  obtain ⟨mv, pl⟩ := h.pull
  have V := h.isPar.valid
  have fu : (parFib n n' K b).IsFund _ _ _ (parFund n n' X b) := Sol.isFund_par X b
  obtain ⟨P', M⟩ := P.comap h.map V (Scal.valid _ hf.valid V)
  have p₀ := isPull_parabolicScalars X S V rfl
  obtain ⟨L, H, hL⟩ := exists_cap _ _ fu hf dim_succ (framed V rfl) p₀ P' (isCocycle_sol S rfl h.tr h.isPar.nil h.isPar.lev.wild) u fun j _ => by
    rw [show ((scL n n' X S).comap (ql b)).ℓ 1 = (scL n n' X S).lat from funext fun x => by rw [Scal.ℓ, map_one, mul_one]; rfl]
    rw [show bigSys R ((scL n n' X S).comap (ql b)) (leviFib n n' K) = bigSys R (scL n n' X S) (leviFib n n' K) from bigSys_comap ..]
    have := cl j
    simp only [List.map_map] at this ⊢
    exact this
  have F : Scal.Framed (lev X 𝒮' A) .univ (Prod.map Vx.g Vx.g) := ⟨P.base, fun _ _ _ => ⟨trivial, rfl⟩, by simp⟩
  refine assemble H (M.isHom P'.valid P.valid) (hC.isHom P.valid P.base) (pairing_comap hf P h.map F (framed V rfl) fun _ => rfl)
    (mid_ext fun s sh k hk g hb z => ?_)
  have e := hL _ _ (Sys.isCo_of _) s _ hb z
  rw [show Sys.desc _ (Sys.of (Φ.overBase (leviFib n n' K) (mid X S b 𝒮 A).act (ql b) (leviVertex b))) = .id from
    Sys.hom_ext fun _ _ _ m => (Sys.isCo_of _).desc_of m, LinearMap.id_apply] at e
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e, show parZeta X S b (inflKer X b T cL) la _ ((mid X S b 𝒮 A).of s (infl X S b k g)) = _ from
      (pl.isCo_pull fu.toIsFam ((h.isPar.isCap (g := dimX K (n + n')) h.ker).isCo pl.valid V (Sys.isCo_of _))).desc_of hb,
    pl.map_pull fu.toIsFam hb _ fun _ => by simp only [cup, Md.parPush_zero h.isPar.nil, Sys.of_zero],
    p₀.map_pull fu.toIsFam (Scal.mem_base.2 (by simp)) _ fun _ => by simp only [cup, sol_zero h.tr, map_zero, Sys.of_zero]]
  conv_lhs => rw [← s.map_id]
  refine Fib.pull_eq_of_coef id fun u hu t r o => ?_
  rw [Prod.map_id, List.map_id, List.map_id]
  by_cases ok : (parFib n n' K b).ok t
  · exact h.term P hμ eC hC hf.valid hk sh hb hu o ok
  have {Y W : Type} [AddCommGroup W] (ℓ) (x : Y → W) : Ch.Pl.coef (parFund n n' X b) ℓ x u t = 0 := funext fun _ => by
    rw [Ch.Pl.coef, parFund, Fib.keep, if_neg (ok ·.1)]; exact zero_smul ..
  simp only [this, cup, Md.parPush_zero h.isPar.nil, sol_zero h.tr, map_zero, Sys.of_zero]

end ArtinAllFields.EF.Op.Bd.LatticeCount
