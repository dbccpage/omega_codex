import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.ScalarSystem
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.FunctionIdentity
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.PassageToLevi
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.ParabolicPushforward
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Bd.LatticeCount₂
open Matrix Ch ArtinAllFields.Cx Lc Topology
open Kron (IsTest IsDist kuhn)
attribute [-simp] coe_units_inv
section
variable {R G Γ Γ' I J J' A B B' Y Z Q W 𝒜 : Type} [CommRing R] [Group G] [Group Γ] [Group Γ'] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup B'] [Module R B'] [AddCommGroup W] [Module R W] [TopologicalSpace Y] {Φ : Sys R Γ' I A} {Ψ : Sys R Γ J B}

theorem map_step {q π f s a} (h : Φ.IsMap Ψ q π f) (m : s ≠ [] → a ∈ Φ.sub s) :
    Φ.map Ψ π f (Φ.of s a) = Ψ.of (s.map π) (f a) ∧ (s.map π ≠ [] → f a ∈ Ψ.sub (s.map π)) := by
  by_cases n : s = []
  · simp [n]
  · exact ⟨h.map_of (m n), fun _ => h.sub s n a (m n)⟩

theorem cap_step {q π g c s a} (h : Φ.IsCap Ψ q π g c) (v : Φ.Valid) (w : Ψ.Valid) (m : s ≠ [] → a ∈ Φ.sub s) :
    Φ.cap Ψ π g c (Φ.of s a) = Ψ.of ((s.take (s.length - g)).map π) (c (s.drop (s.length - (g + 1))) a) ∧
      ((s.take (s.length - g)).map π ≠ [] → c (s.drop (s.length - (g + 1))) a ∈ Ψ.sub ((s.take (s.length - g)).map π)) := by
  by_cases n : s = []
  · simp [n]
  refine ⟨h.cap_of v w (m n), fun k => ?_⟩
  obtain ⟨a, c⟩ := (CapAux.faces g s).resolve_left (mt List.map_eq_nil_iff.2 k)
  exact h.mem_take w (m n) a (List.Subset.refl _) c

theorem faces_assoc (r : List I) {D d e : ℕ} (h : D = d + e) : let a := r.take (r.length - e); let c := r.drop (r.length - (D + 1))
    a.take (a.length - d) = r.take (r.length - D) ∧ c.take (c.length - e) = a.drop (a.length - (d + 1)) ∧
      c.drop (c.length - (e + 1)) = r.drop (r.length - (e + 1)) := by
  simp only [List.length_take, List.length_drop, List.take_take, List.drop_drop, List.drop_take]
  exact ⟨congrArg r.take (by omega), congrArg₂ (fun i j => (r.drop j).take i) (by omega) (by omega), congrArg r.drop (by omega)⟩

theorem lin_integ {V : Submodule R (Z → W)} {L : (Z → W) → Q → W} (l : LinOn V L) {μ : Set Y → R} (d : IsDist .univ μ) {F : Y → Z → W} (s : IsSch .univ F)
    (m : ∀ y, F y ∈ V) (q) : L (fun a => integ μ (F · a)) q = integ μ fun y => L (F y) q := by
  have t : IsSch .univ fun y => (⟨F y, m y⟩ : V) := s.of_le (.desc _ Subtype.val s.1 Subtype.val_injective) fun _ e => Subtype.ext e
  exact (congrArg (L · q) (funext fun a => integ_map d t (.proj a ∘ₗ V.subtype))).trans (integ_map d t (.proj q ∘ₗ l.lm)).symm

theorem bigSys_comap [Group Y] [IsTopologicalGroup Y] {α : G →* Equiv.Perm 𝒜} {good} (σ : Scal Γ Y α good) (𝔉 : Fib G I) (q : Γ' →* Γ) :
    bigSys R (σ.comap q) 𝔉 = bigSys R σ 𝔉 :=
  congrArg (fun δ => 𝔉.sys (fun γ => σ.rep R (γ, δ)) ((big σ).fns R)) q.map_one

theorem pairing_comap [Group Y] [IsTopologicalGroup Y] {α : G →* Equiv.Perm 𝒜} {good D f} {σ : Scal Γ Y α good} {𝔉 : Fib G I} (h : 𝔉.IsFund D α good f)
    {Φ : Sys R (G × Γ) (I × J) A} {μ} (P : Sys.IsPairing (σ.sys 𝔉 Ψ) Ψ Φ μ) {Ψ' : Sys R Γ' J' B'} {q : Γ' →* Γ} {π φ} (m : Ψ'.IsMap Ψ q π φ) {g g'}
    (F : Scal.Framed Ψ .univ g) (F' : Scal.Framed Ψ' .univ g') (e : ∀ j, g (π j) = q (g' j)) :
    Sys.map _ Φ (Prod.map id π) id ∘ₗ Sys.pairing ((σ.comap q).sys 𝔉 Ψ') Ψ' (Φ.overBase 𝔉 Ψ'.act q π) (fun b => μ (φ b)) ((σ.comap q).lift 𝔉 Ψ' D f g' · 1) =
      Sys.pairing (σ.sys 𝔉 Ψ) Ψ Φ μ (σ.lift 𝔉 Ψ D f g · 1) ∘ₗ Ψ'.map Ψ π φ := Sys.hom_ext fun s n b hb => by
  obtain ⟨P', M⟩ := P.comap m F'.valid (Scal.valid _ h.valid F'.valid)
  obtain ⟨τ, hτ, -⟩ := σ.isCarrier h F
  obtain ⟨τ', hτ', -⟩ := (σ.comap q).isCarrier h F'
  have hf := h.toIsFam
  have p := (σ.comap q).isPull h.valid F'
  have o : (1 : R) ∈ (Scal.base Ψ' .univ).sub s := Scal.mem_base.2 (by simp)
  have k := m.sub s n b hb
  rw [LinearMap.comp_apply, LinearMap.comp_apply, m.map_of hb, Sys.pairing, Sys.pairing, (P.isCo hτ F.isOne (σ.isLift hf F hτ).1).desc_of k,
    (P'.isCo hτ' F'.isOne (Scal.isLift _ hf F' hτ').1).desc_of hb, Scal.lift, Scal.lift, P'.ev_pull p hf o hb,
    P.ev_pull (σ.isPull h.valid F) hf (Scal.mem_base.2 (by simp)) k, p.map_pull hf o _ (by simp)]
  refine .symm (Fib.pull_eq_of_coef π fun u hu t r c => ?_)
  rw [M.map_of (P'.sub hb c.1 (fun i k => c.2.2 (List.mem_map_of_mem k)) (Ch.Pl.coef_sub p hf o hu c).1)]
  refine congrArg (fun x => Φ.of _ (μ (φ b) x)) (funext fun y => ?_)
  simp only [Ch.Pl.coef, List.map_map, Function.comp_def, e]; rfl
end

open Blk (pm)
variable {p n : ℕ} [Fact p.Prime] [NeZero n] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S : Set (Pl K)} {𝒮 𝒮' : Submodule R (LA n K → W)} {A A' : Set (Pos K)} {la : (Af K)ˣ → R} {cL : LeviKernel₃ n K R} {f : LeviFamily₂ n K}
  {T : List (GeneralLinearOver K (n + 1) × GeneralLinearOver K (n + 1)) → LeviMatrix₅ n K → Set (Fin n → Af K) → R}

theorem dim_succ : dimX K (n + 1) = dimX K n + dimX K 1 + 2 * (deg K * n) := by simp only [dimX, deg]; ring

theorem isMap_bare : (lev X 𝒮' A).IsMap (lev X 𝒮' A) id bare id :=
  ⟨fun _ _ => Prod.ext rfl (Vx.ext rfl (Set.image_empty _).symm), fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m,
    fun s _ a _ m => by rw [lev_null, List.map_map]; exact m⟩

theorem htpy_bare (v : (lev X 𝒮' A).Valid) : Htpy R 0 ((lev X 𝒮' A).map (lev X 𝒮' A) bare id) id := by
  have I : (lev X 𝒮' A).IsMap (lev X 𝒮' A) id id id := { isMap_bare (X := X) (𝒮' := 𝒮') (A := A) with act := fun _ _ => rfl, null := by simp }
  have e : (lev X 𝒮' A).map (lev X 𝒮' A) id id = .id := Sys.hom_ext fun s _ a m => by rw [I.map_of m, List.map_id]; rfl
  refine (isMap_bare.prism I v v fun s _ a m => ⟨m, fun k => ?_⟩).trans (.of_eq (LinearMap.congr_fun e))
  rw [lev_null, List.map_id, List.map_append, List.map_map]
  exact mem_vanish.2 fun x h => mem_vanish.1 k x fun F c => h F fun v m => (List.mem_append.1 m).elim (c v) (c v)

theorem assemble {M N P Q : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N] [AddCommGroup P] [Module R P] [DifferentialGrading P]
    [AddCommGroup Q] [Module R Q] [DifferentialGrading Q] (dg : IsDifferentialGraded R N) {e : ℤ} {u : R} {L L' : M →ₗ[R] P} {m : P →ₗ[R] Q} {c : Q →ₗ[R] N} {k : N →ₗ[R] N}
    {l : N →ₗ[R] Q} {t : M →ₗ[R] N} {z : M →ₗ[R] M} (H : Htpy R e L ⇑(u • L')) (hm : IsHom 0 m) (hc : IsHom (-e) c) (hk : IsHom 0 k) (ki : Htpy R 0 k id)
    (hl : IsHom e l) (ht : IsHom 0 t) (e₁ : m ∘ₗ L' = l ∘ₗ t) (e₂ : t ∘ₗ z = (k ∘ₗ c ∘ₗ m) ∘ₗ L) : Htpy R 0 (t ∘ z) (⇑(u • c ∘ₗ l) ∘ t) := by
  refine (((((H.left hm).left hc).left hk).cast (by simp)).add (((((ki.right hc).right hl).right ht).smul dg u).cast (by simp))).congr fun x => ?_
  simp only [LinearMap.ext_iff, LinearMap.comp_apply] at e₁ e₂
  simp [e₁, e₂]; abel

theorem mid_ext {M : Type} [AddCommGroup M] [Module R M] {F G : (mid X S b 𝒮 A).Ch →ₗ[R] M}
    (h : ∀ s, Shares s (endSub n K b) → ∀ k ∈ 𝒮, ∀ g, infl X S b k g ∈ (mid X S b 𝒮 A).sub s → infl X S b k g ≠ 0 →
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

theorem cochain_of_exact {c c' : Ker (n + 1) (n + 1) K R} (hc : (parSite n R X b).IsCochain c) (nil : c' [] = 0) (ex : (parSite n R X b).IsExact (c - c')) :
    (parSite n R X b).IsCochain c' := by
  obtain ⟨k, hk, e⟩ := ex
  replace e (s U) (a : (parSite n R X b).allowed s) (t : IsTest .univ U) : c' s U = c s U - cob (k · U) s := by simp [← e s U a t]
  have al {s t} (a : (parSite n R X b).allowed s) (le : t ⊆ s) : (parSite n R X b).allowed t := fun v m => a v (le m)
  refine ⟨nil, fun s a => ((hc.dist s a).sub (.cob fun t le => hk.dist t (al a le))).congr fun U => e s U a, fun s U a t d => ?_, fun g m s U a t => ?_⟩
  · rw [e s U a t, hc.supp s U a t d, sub_eq_zero, ← ArtinSoluble.Z.K.cob_zero (s := s)]
    exact ArtinSoluble.Z.K.cob_congr fun u le _ => (hk.supp u U (al a le) t
      (Set.disjoint_left.2 fun y u hy => Set.disjoint_left.1 d u fun F sh => hy F fun v m => sh v (le m))).symm
  · rw [e s U a t, e, mul_sub, hc.sym g m s U a t, ArtinSoluble.Z.K.cob_map, sub_right_inj]
    · exact (ArtinSoluble.Z.K.map_cob (AddMonoidHom.mulLeft g.2.2) ..).trans (ArtinSoluble.Z.K.cob_congr fun u le _ => hk.sym g m u U (al a le) t)
    all_goals obtain ⟨γ, m, rfl⟩ := m
    exacts [Md.shares_mv ⟨_, m.1⟩ ⟨_, m.2⟩ a, t.image (Tr.mvHomeo X γ) (Set.mapsTo_univ _ _)]

theorem pt_on {N : ℕ} {a x : GA K N} {y} (h : idem S • x.val = idem S • (y * a.val)) :
    part S (ZetaPairing.pt S (a, y)) = part S (a * x⁻¹) ∧ part Sᶜ (ZetaPairing.pt S (a, y)) = part Sᶜ a := by
  rw [ZetaPairing.pt_eq (g := x * a⁻¹) (by rw [Tr.Rel, Units.val_mul, ← smul_mul_assoc, h, smul_mul_assoc, Units.mul_inv_cancel_right])]
  simp [mix_eq, part_part]

variable (X b S 𝒮 𝒮' A A' la cL T) in
structure Data : Prop where
  tr : IsRadTrace X b T
  cls : IsClassFn S la
  dist : ∀ s, IsDist .univ (cL s)
  ker : (parSite n R X b).IsCochain (inflKer X b T cL)
  isPar : IsPar X S A' (mid X S b 𝒮 A)
  pull : ∃ mv, (parFib n K b).IsPull (X.latAct.comp (par _).subtype) X.good (mid X S b 𝒮 A) (parabolicCorrespondence X b (mid X S b 𝒮 A)) mv (parKer X b S la)
    (X.zetaLattice S (cong p K _))
  map : (mid X S b 𝒮 A).IsMap (lev X 𝒮' A) (ql b) (leviVertex₂ b) (count R X S b)
  lin : LinOn (midCoef X S b 𝒮) (count R X S b)
  unr : ∀ k ∈ 𝒮, Md.IsUnr p S k
  unr' : ∀ k ∈ 𝒮', Md.IsUnr p S k

variable (h : Data X b S 𝒮 𝒮' A A' la cL T) {r : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K (n + 1))} {x : Pt (n + 1) (n + 1) K → W}
include h

theorem Data.count_push (hx : x ∈ schwartzTensor _ (midCoef X S b 𝒮)) (m) : count R X S b (push (inflKer X b T cL) r x) m =
    integ (cL (((r.take (r.length - 2 * (deg K * n))).map pairUp).map (leviPairVertex b))) fun y => count R X S b
      (fun a => integ (T (((r.drop (r.length - (2 * (deg K * n) + 1))).map pairUp).map Vx.g) y) fun z => x (a, blockMat X b y z)) m := by
  obtain ⟨s, k⟩ := mem_schwartzTensor.1 hx
  replace s : IsSch .univ fun (y : LeviMatrix₅ n K × _) a => x (a, blockMat X b y.1 y.2) := s.precomp (Md.isClosedEmbedding_blockMat (X := X) (b := b))
  rw [List.map_take (f := pairUp), List.map_drop (f := pairUp), ← r.length_map pairUp]
  generalize ht : List.map Vx.g (List.drop _ (r.map pairUp)) = t
  have e (y) : (fun a => integ (T t y) fun z => x (a, blockMat X b y z)) = integ (T t y) fun z a => x (a, blockMat X b y z) :=
    funext fun a => integ_map (h.tr.dist t y) (isSchwartz_slice₂ s y) (LinearMap.proj a)
  simp only [e]
  rw [← lin_integ h.lin (h.dist _) (isSchwartz_integral (h.tr.dist t) (h.tr.smooth t) s) fun y => integ_mem (h.tr.dist t y).empty (isSchwartz_slice₂ s y) fun _ => k _]
  refine congrArg (count R X S b · m) (funext fun a => ?_)
  simp only [← e]
  rw [← fubini (h.tr.dist t) (h.tr.smooth t) (h.dist _) (s.comp (· a) rfl), ← ht]
  rfl

variable {Φ : Sys R ((GeneralLinearOver K n × GeneralLinearOver K 1) × GeneralLinearOver K n × GeneralLinearOver K 1) ((FibreVertex₂ K n × FibreVertex₂ K 1) × SubspaceFlagVertex K n × SubspaceFlagVertex K 1) (LA n K × LeviMatrix₅ n K → W)}
  {μ : (LA n K → W) → (LA n K → R) →ₗ[R] LA n K × LeviMatrix₅ n K → W}
  (P : Sys.IsPairing ((scL n X S).sys (leviFib n K) (lev X 𝒮' A)) (lev X 𝒮' A) Φ μ)
  (hμ : ∀ k ∈ 𝒮', ∀ ψ z, μ k ψ z = ψ (ZetaPairing.pt S (z.1.1, z.2.1), ZetaPairing.pt S (z.1.2, z.2.2)) • leviKer X S (fun x y => eps p .univ R x⁻¹ * la (x * y)) k z)
  {C : List ((FibreVertex₂ K n × FibreVertex₂ K 1) × SubspaceFlagVertex K n × SubspaceFlagVertex K 1) → (LA n K × LeviMatrix₅ n K → W) → LA n K → W}
  (eC : ∀ r k a, C r k a = integ (cL (r.map leviPair)) fun y => k (a, y)) (hC : Φ.IsCocycle (lev X 𝒮' A) Prod.fst leviForget (dimX K n + dimX K 1) C)
include P hμ eC hC

theorem Data.term (vf : (leviFib n K).Valid) {s u t k g} (hk : k ∈ 𝒮) (sh : Shares s (endSub n K b)) (hb : infl X S b k g ∈ (mid X S b 𝒮 A).sub s) (hu : u ⊆ s) (o : Ch.Pl.SimplexLiesOnProduct t s r)
    (ok : (parFib n K b).ok t) :
    (mid X S b 𝒮 A).map (lev X 𝒮' A) (leviVertex₂ b) (count R X S b) (cup (dimX K (n + 1)) (fun r => Sys.of _ (r.map Cx.forget)) (parPush X b (inflKer X b T cL)) r
      (Ch.Pl.coef (parFund n X b) (X.zetaLattice S (cong p K _)) (parKer X b S la (infl X S b k g)) u t)) =
    Sys.map _ _ bare id (Φ.cap (lev X 𝒮' A) leviForget (dimX K n + dimX K 1) C
      ((Φ.overBase (leviFib n K) (mid X S b 𝒮 A).act (ql b) (leviVertex₂ b)).map Φ (Prod.map id (leviVertex₂ b)) id
        (cup (2 * (deg K * n)) (fun r ψ => Sys.of _ (r.map (Prod.map (leviFramedVertex b) id)) (μ (count R X S b (infl X S b k g)) ψ))
          (fun r => sol X b T ((r.map pairUp).map Vx.g)) r (Ch.Pl.coef (parFund n X b) (parabolicLattice₃ X b S) (fun _ => (1 : R)) u t)))) := by
  obtain ⟨mv, pl⟩ := h.pull
  have V := h.isPar.valid
  have hf : (parFib n K b).IsFam _ _ _ (parFund n X b) := (Sol.isFund_par X b).toIsFam
  obtain ⟨P', M⟩ := P.comap h.map V (Scal.valid _ vf V)
  have p₀ := isPull_parabolicScalarSystem X S V rfl
  have hx := (Ch.Pl.coef_sub pl hf hb hu o).1
  have hψ := (Ch.Pl.coef_sub p₀ hf (b := (1 : R)) (Scal.mem_base.2 (by simp)) hu o).1
  have ov {i} (m : i ∈ r) := o.2.2 (List.mem_map_of_mem m)
  have lab {i} (m : i ∈ r) := ok.2 _ (o.2.1 (List.mem_map_of_mem m))
  have m₀ := (cap_step (isCocycle_sol S (Ψ := mid X S b 𝒮 A) rfl h.tr h.isPar.nil h.isPar.lev.wild).1 p₀.valid P'.scalar fun _ => hψ).2
  obtain ⟨e₁, m₁⟩ := map_step M fun ne => P'.sub hb ne (List.forall_mem_map.2 fun i m => ov (i := i) (List.mem_of_mem_take m)) (m₀ ne)
  obtain ⟨e₂, m₂⟩ := cap_step hC.1 P.valid P.base m₁
  simp only [cup]
  rw [e₁, e₂, (map_step isMap_bare m₂).1, (map_step h.map (cap_step (h.isPar.isCap h.ker) pl.valid V fun _ => hx).2).1]
  clear e₁ e₂ m₀ m₁ m₂
  obtain ⟨l₁, l₂, l₃⟩ := faces_assoc r (dim_succ (n := n) (K := K))
  simp only [List.length_map, ← List.map_take, ← List.map_drop, l₁, id]
  refine congrArg₂ _ ?_ (funext fun m => ?_)
  · simp only [List.map_map]; exact List.map_congr_left fun i m => levi_forget (lab (List.mem_of_mem_take m)) _ _
  obtain ⟨x, mx, ex⟩ : ∃ x ∈ schwartzTensor _ (midCoef X S b 𝒮), onTri R X b x = _ := (Md.mem_parabolicCorrespondence_sub.1 hx).elim
    (fun e => ⟨0, zero_mem _, (onTri R X b).map_zero.trans e.symm⟩) fun e => by
      have := e.2; rwa [mid_sub, if_pos (by simp [Shares])] at this
  have hc : count R X S b (infl X S b k g) ∈ 𝒮' := h.map.sub s (List.ne_nil_of_mem (ov (List.head_mem o.1))) _ hb
  have pr : Shares (r.map pairUp) (endSub n K b, endSub n K b) :=
    List.forall_mem_map.2 fun i m => ⟨by simpa only [dim_end] using lab m, .inr (.inr (sh _ (ov m)))⟩
  rw [← ex, Md.parPush_onTri h.ker (Md.shares_sub pr (List.drop_subset _ _)) mx, h.count_push mx, l₂, l₃, eC]
  refine congrArg₂ (fun s => integ (cL s)) ?_ (funext fun y => ?_)
  · simp only [List.map_map]
    exact List.map_congr_left fun i m => have m := List.mem_of_mem_take (List.mem_of_mem_drop m); levi_pair (lab m) (sh _ (ov m))
  rw [hμ _ hc]
  refine count_zetaKernel₂ (φ := fun z => (parFund n X b (u.map (X.zetaLattice S (cong p K _) · z)) t : R)) h.isPar.lev h.cls (h.unr k hk) h.tr (isSchwartz_of_mem_sub₂ hψ)
    (fun x a Y c d => by simp only [zetaLattice_eq_parabolicLattice₂ X S c d, Ch.Pl.coef, zsmul_one]) (fun v hv a => funext fun z => ?_) (fun a z => ?_) (h.unr' _ hc) (fun m₀ e => ?_) _
  · exact LinearMap.eqOn_span (f := LinearMap.proj (a * part Sᶜ v)) (g := LinearMap.proj a) (by rintro _ ⟨k, -, g, rfl⟩; exact Md.infl_right hv)
      ((mem_schwartzTensor.1 mx).2 (blockMat X b y z))
  · simpa only [Ch.Pl.coef, parKer, Md.onTri_apply, if_pos (Md.blockMat_mem _ _), Int.cast_smul_eq_zsmul] using congrFun ex (a, blockMat X b y z)
  have a := pt_on (x := m₀.1) (a := m.1) (y := y.1) (S := S) (congrArg Prod.fst e)
  have c := pt_on (x := m₀.2) (a := m.2) (y := y.2) (S := S) (congrArg Prod.snd e)
  exact ⟨Prod.ext a.1 c.1, Prod.ext a.2 c.2⟩

theorem Data.htpy (hf : IsLFund X f) (u : R)
    (cl : ∀ j, ∃ y, (parFib n K b).cls (parFund n X b) (parabolicLattice₃ X b S j) (cup (2 * (deg K * n)) (fun t => (bigSys R (scL n X S) (leviFib n K)).of (t.map (leviFramedVertex b)))
        fun t => sol X b T ((t.map Vx.g).map (·, j.g))) (fun _ => 1) =
      u • (leviFib n K).cls f (scL n X S).lat (bigSys R (scL n X S) (leviFib n K)).of 1 + d y) :
    Htpy R 0 ((mid X S b 𝒮 A).map (lev X 𝒮' A) (leviVertex₂ b) (count R X S b) ∘ parZeta X S b (inflKer X b T cL) la _)
      (⇑(u • Φ.cap (lev X 𝒮' A) leviForget (dimX K n + dimX K 1) C ∘ₗ Sys.pairing ((scL n X S).sys (leviFib n K) (lev X 𝒮' A)) (lev X 𝒮' A) Φ μ
        ((scL n X S).lift _ _ (dimX K n + dimX K 1) f (Prod.map Vx.g Vx.g) · 1)) ∘ (mid X S b 𝒮 A).map (lev X 𝒮' A) (leviVertex₂ b) (count R X S b)) := by
  obtain ⟨mv, pl⟩ := h.pull
  have V := h.isPar.valid
  have fu : (parFib n K b).IsFund _ _ _ (parFund n X b) := Sol.isFund_par X b
  obtain ⟨P', M⟩ := P.comap h.map V (Scal.valid _ hf.valid V)
  have p₀ := isPull_parabolicScalarSystem X S V rfl
  obtain ⟨L, H, hL⟩ := exists_cap _ _ fu hf dim_succ (framed V rfl) p₀ P' (isCocycle_sol S rfl h.tr h.isPar.nil h.isPar.lev.wild) u fun j _ => by
    rw [show ((scL n X S).comap (ql b)).ℓ 1 = (scL n X S).lat from funext fun x => by rw [Scal.ℓ, map_one, mul_one]; rfl]
    rw [show bigSys R ((scL n X S).comap (ql b)) (leviFib n K) = bigSys R (scL n X S) (leviFib n K) from bigSys_comap ..]
    have := cl j
    simp only [List.map_map] at this ⊢
    exact this
  have F : Scal.Framed (lev X 𝒮' A) .univ (Prod.map Vx.g Vx.g) := ⟨P.base, fun _ _ _ => ⟨trivial, rfl⟩, by simp⟩
  obtain ⟨τ, hτ, -⟩ := (scL n X S).isCarrier hf F
  refine assemble P.base.isDifferentialGraded₂ H (M.isHom P'.valid P.valid) (hC.isHom P.valid P.base) (isMap_bare.isHom P.base P.base) (htpy_bare P.base)
    (P.isHom hτ F.isOne (Scal.isLift _ hf.toIsFam F hτ)) (h.map.isHom V P.base) (pairing_comap hf P h.map F (framed V rfl) fun _ => rfl)
    (mid_ext fun s sh k hk g hb z => ?_)
  have e := hL _ _ (Sys.isCo_of _) s _ hb z
  rw [show Sys.desc _ (Sys.of (Φ.overBase (leviFib n K) (mid X S b 𝒮 A).act (ql b) (leviVertex₂ b))) = .id from
    Sys.hom_ext fun _ _ _ m => (Sys.isCo_of _).desc_of m, LinearMap.id_apply] at e
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e, show parZeta X S b (inflKer X b T cL) la _ ((mid X S b 𝒮 A).of s (infl X S b k g)) = _ from
      (pl.isCo_pull fu.toIsFam ((h.isPar.isCap (g := dimX K (n + 1)) h.ker).isCo pl.valid V (Sys.isCo_of _))).desc_of hb,
    pl.map_pull fu.toIsFam hb _ fun _ => by simp only [cup, Md.parPush_zero h.isPar.nil, Sys.of_zero],
    p₀.map_pull fu.toIsFam (Scal.mem_base.2 (by simp)) _ fun _ => by simp only [cup, sol_zero h.tr, map_zero, Sys.of_zero]]
  conv_lhs => rw [← s.map_id]
  refine Fib.pull_eq_of_coef id fun u hu t r o => ?_
  rw [Prod.map_id, List.map_id, List.map_id]
  by_cases ok : (parFib n K b).ok t
  · exact h.term P hμ eC hC hf.valid hk sh hb hu o ok
  have {Y W : Type} [AddCommGroup W] (ℓ) (x : Y → W) : Ch.Pl.coef (parFund n X b) ℓ x u t = 0 := funext fun _ => by
    rw [Ch.Pl.coef, parFund, Fib.keep, if_neg (ok ·.1)]; exact zero_smul ..
  simp only [this, cup, Md.parPush_zero h.isPar.nil, sol_zero h.tr, map_zero, Sys.of_zero]

end ArtinAllFields.Bd.LatticeCount₂
