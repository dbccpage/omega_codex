import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AbsoluteClass.KernelPrimitive
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AbsoluteClass.Naturality
noncomputable section
open scoped Classical
open Matrix Function
namespace ArtinAllFields.Cx.Ab
open Ch Lc
open Kron (IsTest IsDist)
open ArtinSoluble.Z.K (prism cob_map cob_congr cob_add cob_prism prism_mem map_prism)
variable {p N D g : ℕ} [Fact p.Prime] [NeZero N] {K R W W' I J V 𝒜 : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W'] {X : Side p K} {S : Set (Pl K)} {U₁ U₂ : Subgroup (GA K N)} {Φ : Mat K N N → R} {c : Ker N N K R} {la : (Af K)ˣ → R}
  {π 𝒮 : Submodule R (GA K N → W)} {𝒮' : Submodule R (GA K N → W')}

theorem isSrc_sys : IsSrc X (coef S U₂ π) (X.sys (coef S U₂ π) .univ) id :=
  ⟨X.valid_sys, fun _ _ => rfl, fun _ _ n => funext fun a => n a fun _ _ => .inr (.inr trivial), rfl, rfl⟩

theorem isPull_sys (h : X.IsZetaDatum S U₁ U₂ Φ c la) {𝔉 : Fib (GeneralLinearOver K N) I} (v : 𝔉.Valid) (π : Submodule R (GA K N → W)) :
    𝔉.IsPull X.latAct X.good (X.sys (coef S U₂ π) .univ) (big X S (coef S U₁ π) 𝔉 (X.sys (coef S U₂ π) .univ)) X.mv (X.zetaKernel S U₂ Φ la) (X.zetaLattice S U₁) :=
  isPull (e := fun _ => id) h v isSrc_sys ⟨fun _ _ _ => id, fun _ _ => id, fun _ _ _ => rfl, fun _ _ => rfl⟩

variable (X 𝒮 g) in
abbrev capCo (q : V → SubspaceFlagVertex K N) (μ : List V → Set (Mat K N N) → R) := cup g (fun r => (X.sys 𝒮 ∅).of (r.map q)) (pushforwardIntegral μ)

theorem IsKer.nat {act} {μ : List V → Set (Mat K N N) → R} (h : IsKer X S act μ) {T} (m : (X.sys 𝒮 ∅).IsMap (X.sys 𝒮' ∅) id id T) (q r x) (hx : x ∈ testFunctionsOnInvertibles S 𝒮) :
    Sys.map _ _ id T (capCo g X 𝒮 q μ r x) = capCo g X 𝒮' q μ r fun z => T (fun a => x (a, z.2)) z.1 := by
  refine (m.map_of (h.push_mem hx _)).trans (congrArg₂ _ (List.map_id _) ?_)
  generalize r.drop _ = r
  obtain ⟨s, mem⟩ := mem_schwartzTensor.1 hx.1
  have s : IsSch (invs N S) fun y a => x (a, y) := { s with sub := fun y n => by_contra fun k => n (funext fun a => hx.2 (a, y) k) }
  have lin : LinOn 𝒮 T := m.lin [default] (by simp)
  have mem : ∀ v ∈ s.finite.toFinset, v ∈ 𝒮 := by simpa using mem
  rw [show pushforwardIntegral μ r x = _ from funext fun a => integ_map (h.dist r) s (.proj a)]
  change T (integ _ _) = _
  rw [s.integ_eq (h.dist r).empty, Pl.lin_sum lin fun v k => 𝒮.smul_mem _ (mem v k), Finset.sum_congr rfl fun v k => lin.smul _ _ (mem v k)]
  exact funext fun a => (Finset.sum_apply ..).trans (integ_comp (h.dist r) s (T · a) (congrFun lin.zero a)).symm

theorem pull_nat {M M' : Type} [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M'] (h : X.IsZetaDatum S U₁ U₂ Φ c la) {φ : (GA K N → W) → W'}
    (lin : LinOn (coef S U₂ π) (locOp S φ)) {𝔉 : Fib (GeneralLinearOver K N) I} {Ψ α good f} (e : J → _ → 𝒜) (pr : J → SubspaceFlagVertex K N)
    (P : 𝔉.IsPull α good Ψ (big X S 𝒮 𝔉 Ψ) X.mv (X.zetaKernel S U₂ Φ la) fun j z => e j (X.zetaLattice S U₁ (pr j) z)) (hf : 𝔉.IsFam D α good f) {s b}
    (hb : b ∈ Ψ.sub s) (hb' : b ∈ coef S U₂ π) (L : M →ₗ[R] M') {θ : _ → (Pt N N K → W) → M} {θ' : _ → (Pt N N K → W') → M'} (o : ∀ r, θ r 0 = 0)
    (k : ∀ r, ∀ x ∈ testFunctionsOnInvertibles S 𝒮, L (θ r x) = θ' r fun z => locOp S φ (fun a => x (a, z.2)) z.1) :
    L (𝔉.pull D f (fun j z => e j (X.zetaLattice S U₁ (pr j) z)) θ s (X.zetaKernel S U₂ Φ la b)) =
      𝔉.pull D f (fun j z => e j (X.zetaLattice S U₁ (pr j) z)) θ' s (X.zetaKernel S U₂ Φ la (locOp S φ b)) := by
  rw [P.map_pull hf hb _ o, P.pull_congr hf hb fun r _ _ => k r]
  exact Finset.sum_congr rfl fun n _ => congrArg _ (congrArg _ (funext fun t => congrArg (fun x => ez (θ' · x) t _)
    (funext fun z => slice_nat h lin hb' (fun l => f ((s.take (n + 1)).map fun j => e j (l (pr j))) t) z.1 z.2)))

variable (X S R U₁) in
abbrev Fam := ∀ C : X.Coef N R S, List (SubspaceFlagVertex K N) → (GA K N → C.W) → (X.sys (coef S U₁ C.π) ∅).Ch

variable (U₂) in
structure IsNull (Z H : Fam R X S U₁) : Prop where
  co : ∀ C, (X.sys (coef S U₂ C.π) .univ).IsCo (H C)
  deg : ∀ C s, ∀ b ∈ coef S U₂ C.π, H C s b ∈ DifferentialGrading.X s.length
  nat : ∀ (C C' : X.Coef N R S) φ, LinOn (coef S U₂ C.π) (locOp S φ) → (X.sys (coef S U₁ C.π) ∅).IsMap (X.sys (coef S U₁ C'.π) ∅) id id (locOp S φ) →
    ∀ s, ∀ b ∈ coef S U₂ C.π, Sys.map _ _ id (locOp S φ) (H C s b) = H C' s (locOp S φ b)
  eq : ∀ C s, ∀ b ∈ coef S U₂ C.π, Z C s b = d (H C s b) + cob (H C · b) s

variable (h : X.IsZetaDatum S U₁ U₂ Φ c la) {e} (he : (X.absSite N R S).IsCocycle (dimX K N - 1) e)
include he

theorem isCo_abs : (big X S (coef S U₁ π) (tits K N) (X.sys (coef S U₂ π) .univ)).IsCo
    (capCo (dimX K N - 1) X (coef S U₁ π) Prod.fst fun r => e (r.map (Prod.map Vx.g Vx.g))) :=
  (IsKer.isCap (𝔉 := tits K N) (Ψ := X.sys (coef S U₂ π) .univ) ((isKer_abs he.1).comap (Prod.map Vx.g Vx.g) fun _ _ => rfl) id (fun _ _ => rfl) (by simp)).isCo
    (valid_big X.valid_sys Cut.valid_tits X.valid_sys) X.valid_sys (Sys.isCo_of _)

include h

theorem null_stokes {f} (F : PullbackFace.IsFace (fib K N N) (tits K N) (X.fund N N) InFace forgetAux f) (ex : (X.absSite N R S).IsExact (e - absKer c)) :
    ∃ H : Fam R X S U₁, IsNull U₂ (fun _ s b => X.zetaCo S U₁ U₂ Φ c la (Sys.of _) s b + X.absZetaCo S U₁ U₂ Φ f e la (Sys.of _) s b) H := by
  obtain ⟨μ, k, hμ⟩ := exists_prim h.ker h.lev ex
  replace k := k.comap (act' := fun γ => Prod.map (γ.1 • ·) (γ.2 • ·)) pairUp pairUp_act
  have hf := (X.isFund N N).1
  rw [← dimX_sub_one_add_one] at hf
  have P (C : X.Coef N R S) := isPull_sys h (Cut.valid_fib (m := N)) C.π
  let θ₀ (C : X.Coef N R S) := capCo (dimX K N - 1) X (coef S U₁ C.π) (forgetAux ·.1) fun r => μ (r.map pairUp)
  let θ C (r : List _) x := (-1 : ℤ) ^ (r.length + (dimX K N - 1)) • θ₀ C r x
  have co C : (big X S (coef S U₁ C.π) (Cut.ab (fib K N N)) (X.sys (coef S U₂ C.π) .univ)).IsCo (θ C) := .byLength fun n =>
    ((IsKer.isCap (𝔉 := Cut.ab (fib K N N)) (Ψ := X.sys (coef S U₂ C.π) .univ) k forgetAux forget_smul nofun).isCo
      (valid_big X.valid_sys (Cut.valid_ab Cut.valid_fib) X.valid_sys) X.valid_sys (Sys.isCo_of _)).zsmul ((-1) ^ (n + (dimX K N - 1)))
  have o C r := ((co C).lin r).zero
  refine ⟨_, fun C => PullbackFace.isCo_pull (P C) hf (co C), fun C s b hb => (P C).pull_mem hf hb (o C) fun r l _ _ _ _ => zsmul_mem (Sys.of_mem (by simp; omega)) _,
    fun C C' φ lin m s b hb => pull_nat h lin (fun _ => id) id (P C) hf hb hb _ (o C) fun r x hx => (map_zsmul ..).trans (congrArg _ (k.nat m _ r x hx)),
    fun C s b hb => ?_⟩
  rw [← eq_sub_iff_add_eq.1 (PullbackFace.pull_cob (s := s) (P C) hf F (isCo_abs he) (co C) hb ?_), ← add_assoc, (P C).map_pull hf hb _ (o C),
    ← (P C).pull_add hf hb (by simp [o]) (by simp [o]),
    (P C).pull_congr (η' := capCo (dimX K N - 1 + 1) X (coef S U₁ C.π) (forgetAux ·.1) fun r => c (r.map pairUp)) hf hb]
  · simp only [dimX_sub_one_add_one, Side.zetaCo, Side.transfer, Prod.map_id, List.map_id]; rfl
  · intro r _ _ x hx
    have a : cob (θ₀ C · x) r = d (θ₀ C r x) + (-1 : ℤ) ^ (r.length + (dimX K N - 1)) •
        -capCo (dimX K N - 1 + 1) X (coef S U₁ C.π) (forgetAux ·.1) (fun r => c (r.map pairUp)) r x := by
      refine (coboundary_alexanderWhitney₂ (dimX K N - 1) (m := fun t u : List (FibreVertex₂ K N × SubspaceFlagVertex K N) => (X.sys (coef S U₁ C.π) ∅).of (t.map fun v : FibreVertex₂ K N × SubspaceFlagVertex K N => forgetAux v.1) (pushforwardIntegral (fun r => μ (r.map pairUp)) u x))
        (funext fun _ => Sys.of_nil) r).trans (congrArg₂ _ ((X.valid_sys.d_of (k.push_mem hx _)).trans (cob_map ..)).symm (congrArg _ ?_))
      have lin := (X.sys (coef S U₁ C.π) ∅).isCo_of.lin
      have kc := isKer_site (S := S) h.ker
      rw [aw, ← Pl.lin_cob (lin _) fun t _ => k.push_mem hx t, k.cob_push hx, ← neg_one_smul R]
      refine .trans (congrArg _ (funext fun a => ?_)) ((lin _).smul _ _ (kc.push_mem hx _))
      exact (integ_congr (isSch hx a) fun U t _ => by rw [neg_one_mul, ← (hμ _ U t).1, cob_map]).trans (integ_mul_left (kc.dist _).empty (isSch hx a) (-1))
    simp only [θ, pow_add, mul_smul, Shuffle.cob_sign, ArtinSoluble.Z.K.cob_smul, a]
    obtain x | x := neg_one_pow_eq_or ℤ r.length <;> obtain y | y := neg_one_pow_eq_or ℤ (dimX K N - 1) <;> simp [x, y]
  rintro r ne ok ⟨E, bd⟩ x hx
  have ne : r.map Prod.fst ≠ [] := by simpa
  by_cases t : (tits K N).bd ((r.map Prod.fst).map forgetAux)
  · have z n f : (X.sys (coef S U₁ C.π) ∅).of ((r.map (forgetAux ·.1)).take n) f = 0 :=
      Sys.of_null (null_of_bd X _ (Cut.valid_tits.bd_anti (List.take_subset ..) (by rwa [List.map_map] at t)) _)
    simp [θ, θ₀, cup, comp_def, z]
  have triv {i} (sh : Shares (r.map Prod.fst) (E, i)) (a : E ≠ ⊥) (b : E ≠ ⊤) := t ⟨E, a, b, Cut.sh₁ sh fun _ k => ⟨_, k, rfl⟩⟩
  obtain ⟨a, sh⟩ | ⟨a, sh⟩ := bd
  · obtain rfl := not_not.1 (triv sh a)
    rw [if_pos ⟨⟨ok, sh⟩, fun b => t ((equi_cut_tits_fgt N).mor.bd _ ne ⟨ok, sh⟩ b)⟩]
    simp only [cup, List.length_map, ← List.map_take, ← List.map_drop, List.map_map]
    refine congrArg (fun f => (-1 : ℤ) ^ (r.length + (dimX K N - 1)) • (X.sys (coef S U₁ C.π) ∅).of _ f) (funext fun a => ?_)
    refine integ_congr (isSch hx a) fun U t _ => ((hμ _ U t).2.1 ?_).trans (by simp only [List.map_map]; rfl)
    exact List.forall_mem_map.2 fun v m => by simpa [pairUp] using sh _ (List.mem_map_of_mem (List.mem_of_mem_drop m))
  · obtain rfl := not_not.1 (triv sh · a)
    rw [if_neg fun k => by simpa using Cut.shares_le ne k.1.2 sh (NeZero.pos N)]
    refine smul_eq_zero_of_right _ (Sys.of_null fun a _ => integ_eq_zero (isSch hx a) fun U t _ => (hμ _ U t).2.2 ?_)
    exact List.forall_mem_map.2 fun v m => by simpa [pairUp] using sh _ (List.mem_map_of_mem (List.mem_of_mem_drop m))

theorem null_prism {F} {f f' : List (Set (GA K N)) → _} {u : ℤˣ}
    (hF : (tits K N).IsFam (dimX K N - 1) ((Equiv.Perm.sumCongrHom _ _).comp (X.latAct.prod X.latAct)) (.inl '' X.good ∪ .inr '' X.good) F)
    (l : ∀ a, F (List.map .inl a) = f a) (r : ∀ a, F (List.map .inr a) = u • f' a) : ∃ H : Fam R X S U₁,
    IsNull U₂ (fun _ s b => (u : ℤ) • X.absZetaCo S U₁ U₂ Φ f' e la (Sys.of _) s b - X.absZetaCo S U₁ U₂ Φ f e la (Sys.of _) s b) H := by
  let Ψ (C : X.Coef N R S) := Pl.comap (X.sys (coef S U₂ C.π) .univ) (fun γ (j : SubspaceFlagVertex K N × Bool) => (γ • j.1, j.2)) Prod.fst
  let lab (j : SubspaceFlagVertex K N × Bool) (x : Set (GA K N)) := bif j.2 then Sum.inr x else Sum.inl x
  have P (C : X.Coef N R S) := isPull (π := C.π) (Ψ := Ψ C) (pr := Prod.fst) (e := lab) (α := (Equiv.Perm.sumCongrHom _ _).comp (X.latAct.prod X.latAct))
    (good := .inl '' X.good ∪ .inr '' X.good) h Cut.valid_tits
    ⟨Pl.comap_valid X.valid_sys (by simp) (by simp [mul_smul]) fun _ _ => rfl, fun _ _ => rfl, fun _ _ n => funext fun a => n a fun _ _ => .inr (.inr trivial), rfl, rfl⟩
    ⟨by simp [lab, Injective], by simp [lab], by simp [lab], fun _ _ => rfl⟩
  let fr (v : SubspaceFlagVertex K N × SubspaceFlagVertex K N × Bool) := (v.1.g, v.2.1.g)
  have k := (isKer_abs he.1).comap (act' := fun γ v => (γ.1 • v.1, γ.2 • v.2.1, v.2.2)) fr fun _ _ => rfl
  have cy (C : X.Coef N R S) := IsKer.isCocycle (𝒮 := coef S U₁ C.π) (g := dimX K N - 1) (𝔉 := tits K N) (Ψ := Ψ C) k id (fun _ _ => rfl) (by simp)
    fun _ U t => (cob_map ..).symm.trans (he.closed _ U trivial t)
  have cθ C := (cy C).1.isCo (P C).valid X.valid_sys (Sys.isCo_of _)
  let Z (C : X.Coef N R S) s b := (tits K N).pull (dimX K N - 1) F (fun j z => lab j (X.zetaLattice S U₁ j.1 z))
    (capCo (dimX K N - 1) X (coef S U₁ C.π) Prod.fst fun r => e (r.map fr)) s (X.zetaKernel S U₂ Φ la b)
  have co C : (Ψ C).IsCo (Z C) := (P C).isCo_pull hF (cθ C)
  have hom C : IsHom 0 ((Ψ C).desc (Z C)) := by
    rw [show (Ψ C).desc (Z C) = _ from ((P C).isCo hF (cθ C)).2]
    exact (((cy C).isHom (P C).valid X.valid_sys).comp ((P C).isHom hF)).cast (add_neg_cancel _)
  refine ⟨fun C s b => prism (·, false) (·, true) (Z C · b) s, fun C => .of_comb X.valid_sys (fun _ => rfl) fun s _ γ r a b x ⟨ha, hb, z, m, n, e⟩ => ?_,
    fun C s b hb => prism_mem fun t _ l => ?_, fun C C' φ lin m s b hb => ?_, fun C s b hb => ?_⟩
  · rw [prism_nat (f' := (·, false)) (g' := (·, true)) _ ((Ψ C).act γ) _ fun _ _ => ⟨by rfl, by rfl⟩, ← sub_eq_iff_eq_add, ← ArtinSoluble.Z.K.prism_sub]
    refine .trans (congrArg (prism _ _ · s) (funext fun t => ?_)) (map_prism (DistribSMul.toAddMonoidHom (X.sys (coef S U₁ C.π) ∅).Ch r) ..).symm
    exact sub_eq_iff_eq_add.2 ((co C).comb (P C).base ⟨ha, hb, z, m, isSrc_sys.null _ _ n ▸ zero_mem _, e⟩ (List.Subset.refl t))
  · rw [← (co C).desc_of hb]
    exact (hom C).deg (n := s.length) (Sys.of_mem (by omega))
  · rw [map_prism]
    exact congrArg (prism _ _ · s) (funext fun t => pull_nat h lin lab Prod.fst (P C) hF hb hb _ (fun r => ((cθ C).lin r).zero) (k.nat m _))
  have dZ t : d (Z C t b) = cob (Z C · b) t := by rw [← (co C).desc_d (P C).base hb, ← (hom C).comm, (co C).desc_of hb]
  simp only [map_prism, dZ, cob_prism, add_sub_cancel]
  congr 1
  · rw [← Units.smul_def, smul_eq_iff_eq_inv_smul]
    refine .symm (((P C).map_pull hF hb (DistribSMul.toAddMonoidHom (X.sys (coef S U₁ C.π) ∅).Ch u⁻¹) fun r => ((cθ C).lin r).zero).trans
      (((P C).pull_congr hF hb fun r _ _ x m => (Pl.lin_zsmul ((cθ C).lin r) u⁻¹.val m).symm).trans (Fib.pull_eq_of_coef _ fun v _ t q _ => ?_)))
    have this z := r (v.map (X.zetaLattice S U₁ · z))
    simp only [List.map_map, comp_def] at this
    unfold cup pushforwardIntegral
    simp only [Pl.coef, List.length_map, ← List.map_take, ← List.map_drop, List.map_map, comp_def, lab, cond_true, this, Pi.smul_apply, Units.smul_def,
      smul_smul, smul_eq_mul, Units.inv_mul_cancel_left]; rfl
  · refine .symm (Fib.pull_eq_of_coef _ fun v _ t q _ => ?_)
    have this z := l (v.map (X.zetaLattice S U₁ · z))
    simp only [List.map_map, comp_def] at this
    unfold capCo cup pushforwardIntegral
    simp only [Pl.coef, List.length_map, ← List.map_take, ← List.map_drop, List.map_map, comp_def, lab, cond_false, this]; rfl

end ArtinAllFields.Cx.Ab
