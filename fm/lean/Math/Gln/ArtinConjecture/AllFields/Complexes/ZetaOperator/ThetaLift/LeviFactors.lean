import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.ProductCorrespondence
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaPairing
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.LeviCoefficients
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftLevi
open Ch ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {K R W W' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W'] {X : Side p K} {S : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}

variable (X S χ O) in
def av (ψ : GA K 1 → W) (a : GA K 1) : W := avg X S χ O fun t => ψ (a * t)

section
variable (sm : IsLastVectorLevel X S χ O) {𝒮 𝒮' : Submodule R W} {ψ : GA K 1 → W}
include sm

theorem linOn_av_schwartzOnQuotient : LinOn (schwartzOnQuotient O 𝒮) (av X S χ O) := .of_comb fun r _ x _ y => funext fun a =>
  sm.avg_comb (x.1.compact.comp_homeomorph (.mulLeft a)) (y.1.compact.comp_homeomorph (.mulLeft a)) r

theorem av_comp_linearMap (m : ψ ∈ schwartzOnQuotient O 𝒮) (L : W →ₗ[R] W') (a) : av X S χ O (fun y => L (ψ y)) a = L (av X S χ O ψ a) := by
  have c : HasCompactSupport fun t => ψ (a * t) := m.1.compact.comp_homeomorph (.mulLeft a)
  obtain ⟨C, c, z⟩ := exists_compact_iff_hasCompactSupport.2 c
  obtain ⟨T, e⟩ := sm.avg_sum c
  rw [av, av, e _ _ z, e W' _ fun t n => by simp [z t n]]
  simp

theorem av_mem_of_forall_mem (m : ψ ∈ schwartzOnQuotient O 𝒮) (k : ∀ y, ψ y ∈ 𝒮') (a) : av X S χ O ψ a ∈ 𝒮' :=
  finsum_induction (· ∈ 𝒮') (zero_mem _) (fun _ _ => add_mem) fun _ => 𝒮'.smul_mem _ (k _)

theorem av_chr_smul_translate (m : ψ ∈ schwartzOnQuotient O 𝒮) (g h a) : av X S χ O (fun y => chr X S χ h • ψ (g * y * part S h)) a = av X S χ O ψ (g * a) := by
  simpa only [av, mul_assoc] using sm.avg_shift (φ := fun t => ψ (g * a * t)) (fun u k t => by simp only [← mul_assoc, m.2.2 u k]) h

theorem av_ps_of_mem_sch {ψ : GA K 1 → R} (m : ψ ∈ schwartzOnQuotient (R := R) O ⊤) : av X S χ O ψ ∈ X.ps R S fun _ : Fin 1 => χ := by
  have inv (u) (k : u ∈ O) (a) : av X S χ O ψ (a * u) = av X S χ O ψ a :=
    congrArg (avg X S χ O) (funext fun t => by rw [(comm_one u t).right_comm, m.2.2 u k])
  refine ⟨End.mem_flagged_rank_one_iff.2 fun a t => ?_, fun u k => inv _ (sm.off ⟨u, k, rfl⟩),
    Filter.mem_of_superset (sm.isOpen.mem_nhds O.one_mem) fun u k a => by rw [(comm_one u a).eq, inv u k],
    _, m.1.compact.isCompact.image (Lc.continuous_part Sᶜ), fun a k => finsum_eq_zero_of_forall_eq_zero fun x =>
      smul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (f := ψ) fun h => k ⟨_, h, by simp [part_part, Lc.part_empty]⟩)⟩
  have := av_chr_smul_translate sm m 1 t a
  simp only [one_mul] at this
  refine (Units.eq_inv_mul_iff_mul_eq (χ (part S (X.cls t)))).2 ((av_comp_linearMap sm m (LinearMap.lsmul R R (chr X S χ t)) _).symm.trans (Eq.trans ?_ this))
  exact congrArg (avg X S χ O) (funext fun y => by rw [(comm_one _ y).right_comm]; rfl)

theorem isMap_average : ((one X S O).tot (line X S χ)).IsMap (X.one S χ) Prod.fst Prod.fst (av X S χ O) where
  act _ _ := rfl
  lin _ _ := .of_comb fun r _ a _ b => (linOn_av_schwartzOnQuotient sm).comb r (CorrespondenceFibre₃.mem_sub.1 a).1 (CorrespondenceFibre₃.mem_sub.1 b).1
  eqv γ _ _ _ m := funext (av_chr_smul_translate sm (CorrespondenceFibre₃.mem_sub.1 m).1 (X.emb γ.1)⁻¹ γ.2)
  sub _ _ _ m := av_ps_of_mem_sch sm (CorrespondenceFibre₃.mem_sub.1 m).1
  null s _ ψ _ z := by
    obtain ⟨F, a, b, -⟩ | z := CorrespondenceFibre₃.mem_null.1 z
    · exact (a (by simpa using Submodule.finrank_lt b)).elim
    · rw [show ψ = 0 from funext z, (linOn_av_schwartzOnQuotient (𝒮 := ⊤) sm).zero]
      exact zero_mem _

end

variable (n X S) in
@[simps] def sq : CorrespondenceFibre₃ (GeneralLinearOver K n) (GeneralLinearOver K n) (GA K n) (FibreVertex₂ K n) := ⟨fib K n n, X.emb, (part S).comp X.emb, congruenceAwayFromPlaces p n S⟩

variable (R X S) in
def rankNKernel (φ : GA K n → GA K n → W) (z : Pt n n K) : W := X.zetaKernel (R := R) S (cong p K n) stdTest 1 (φ (ZetaPairing.pt S z)) z

theorem rankNKernel_eq_zker (φ : GA K n → GA K n → W) (z : Pt n n K) :
    rankNKernel R X S φ z = X.zetaKernel (R := R) S (cong p K n) stdTest 1 (fun x => φ (z.1 * (part S x)⁻¹) x) z := by
  refine finsum_congr fun x => ite_congr rfl (fun e => ?_) fun _ => rfl
  have r := Tr.Rel.mul (S := S) e.symm z.1⁻¹
  rw [Units.mul_inv_cancel_right] at r
  rw [show ZetaPairing.pt S z = z.1 * (part S x.out)⁻¹ from (ZetaPairing.pt_eq r).trans (Lc.ga_ext fun v => by by_cases h : v ∈ S <;> simp [h])]

theorem scal_fns_eq_sch_offS : (ZetaPairing.scal n X S).fns R = schwartzOnQuotient (congruenceAwayFromPlaces p n S) ⊤ :=
  Submodule.ext fun _ => ⟨fun h => ⟨⟨h.1, h.2.1, Set.subset_univ _⟩, fun _ => trivial, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

theorem sys_eq (Ψ : OrdinaryCoefficientSystem n K R W) : (ZetaPairing.scal n X S).sys (fib K n n) Ψ = (sq n X S).tot (triv R Ψ.act) := by
  simp only [Scal.sys, scal_fns_eq_sch_offS, CorrespondenceFibre₃.tot, triv_null, Submodule.pi_univ_bot]
  rfl

theorem rep_eq : ((ZetaPairing.scal n X S).rep R).comp (.inl _ _) = permutationRep R (sq n X S).mv := by ext; simp [Scal.rep_apply, ZetaPairing.scal]

variable [NeZero n]

theorem valid_sq : (sq n X S).Valid := ⟨(X.isFund n n).valid, fun _ => comm_off _⟩

variable {c : Ker n n K R} {A : Set (Pos K)} {π : Submodule R (GA K n → W)} (z : X.IsStdZ S c 1) (hA : X.IsSupp S A) {φ : GA K n → GA K n → W}
local notation "𝒞" => coef S (cong p K n) π
include z hA

theorem pairing : Sys.IsPairing ((sq n X S).tot (triv R (X.sys 𝒞 A).act)) (X.sys 𝒞 A) (X.corr n 𝒞 A) (ZetaPairing.pair X S 1) := by
  rw [← sys_eq]; exact ZetaPairing.isPairing π z subset_rfl hA

theorem linOn_zker : LinOn 𝒞 (X.zetaKernel (R := R) S (cong p K n) stdTest 1) := (z.isTransfer (π := π) subset_rfl hA).lin [default] (by simp)

theorem linOn_rankNKernel : LinOn (schwartzOnQuotient (congruenceAwayFromPlaces p n S) 𝒞) (rankNKernel R X S) :=
  .of_comb fun r _ a _ b => funext fun x => congrFun ((linOn_zker z hA).comb r (a.2.1 (ZetaPairing.pt S x)) (b.2.1 (ZetaPairing.pt S x))) x

theorem rankNKernel_tens {f} (m : f ∈ 𝒞) (h : GA K n → R) : rankNKernel R X S (tens f h) = ZetaPairing.pair X S 1 f h :=
  funext fun x => congrFun ((linOn_zker z hA).smul (h (ZetaPairing.pt S x)) f m) x

theorem rankNKernel_mem_tests (m : φ ∈ schwartzOnQuotient (congruenceAwayFromPlaces p n S) 𝒞) : rankNKernel R X S φ ∈ schwartzTensor _ 𝒞 := by
  refine schwartzOnQuotient_induction m (fun f m h k => ?_) fun _ a _ b => ?_
  · rw [rankNKernel_tens z hA m]; exact ZetaPairing.pair_mem z subset_rfl hA m (by rwa [scal_fns_eq_sch_offS])
  · rw [(linOn_rankNKernel z hA).add _ a _ b]; exact add_mem

theorem rankNKernel_equivariant (m : φ ∈ schwartzOnQuotient (congruenceAwayFromPlaces p n S) 𝒞) (γ) : rankNKernel R X S (((sq n X S).tot (X.sys 𝒞 A)).ρ γ φ) = (X.corr n 𝒞 A).ρ γ (rankNKernel R X S φ) := by
  have P := pairing (π := π) z hA
  refine schwartzOnQuotient_induction m (fun f m h k => ?_) fun _ a _ b x y => ?_
  · rw [rankNKernel_tens z hA m, ← P.eqv γ [default] (by simp) f m [] h (CorrespondenceFibre₃.mem_sub.2 ⟨k, .inl fun _ _ _ => ⟨⊥, by simp [Shares]⟩⟩),
      ← rankNKernel_tens z hA (P.base.sub_act γ.2 [] f m)]
    rfl
  · rw [(linOn_rankNKernel z hA).add _ a _ b, (P.valid.lin γ).map_add, ← x, ← y]
    exact (linOn_rankNKernel z hA).add _ ((valid_sq (X := X) (S := S)).act_mem_schwartzOnQuotient P.base γ (s := []) a) _ ((valid_sq (X := X) (S := S)).act_mem_schwartzOnQuotient P.base γ (s := []) b)

theorem isMap_rankNKernel : ((sq n X S).tot (X.sys 𝒞 A)).IsMap (X.corr n 𝒞 A) id id (rankNKernel R X S) where
  act _ _ := rfl
  lin _ _ := .of_comb fun r _ a _ b => (linOn_rankNKernel z hA).comb r (CorrespondenceFibre₃.mem_sub.1 a).1 (CorrespondenceFibre₃.mem_sub.1 b).1
  eqv γ _ _ _ m := rankNKernel_equivariant z hA (CorrespondenceFibre₃.mem_sub.1 m).1 γ
  sub _ _ _ m := rankNKernel_mem_tests z hA (CorrespondenceFibre₃.mem_sub.1 m).1
  null s ne φ m nl := by
    obtain ⟨m, ok | rfl⟩ := CorrespondenceFibre₃.mem_sub.1 m
    swap
    · rw [(linOn_rankNKernel (π := π) z hA).zero]; exact zero_mem _
    have key {𝒮} (le : 𝒮 ≤ 𝒞) (m : φ ∈ schwartzOnQuotient (congruenceAwayFromPlaces p n S) 𝒮) (o : (fib K n n).bd (s.map Prod.fst) ∨ 𝒮 ≤ (X.sys 𝒞 A).null (s.map Prod.snd)) :
        rankNKernel R X S φ ∈ (X.corr n 𝒞 A).null s := by
      refine schwartzOnQuotient_induction m (fun f m h k => ?_) fun x a y b => ?_
      · rw [rankNKernel_tens z hA (le m)]
        exact (pairing z hA).null (s := s.map Prod.snd) (le m) ne (fun _ => List.mem_map_of_mem) (CorrespondenceFibre₃.mem_sub.2 ⟨k, .inl ok⟩)
          (o.imp (fun b => CorrespondenceFibre₃.mem_null.2 (.inl b)) (· m))
      · rw [(linOn_rankNKernel (π := π) z hA).add x (comp_mem_schwartzOnQuotient a id rfl le) y (comp_mem_schwartzOnQuotient b id rfl le)]; exact add_mem
    rw [List.map_id]
    exact (CorrespondenceFibre₃.mem_null.1 nl).elim (fun b => key le_rfl m (.inl b)) fun b =>
      key (𝒮 := 𝒞 ⊓ (X.sys 𝒞 A).null (s.map Prod.snd)) inf_le_left ⟨m.1, fun y => ⟨m.2.1 y, b y⟩, m.2.2⟩ (.inr inf_le_right)

variable (X S c) in
def rankNCap (s : List (FibreVertex₂ K n × SubspaceFlagVertex K n)) (φ : GA K n → GA K n → W) : GA K n → W := push c s (rankNKernel R X S φ)

variable (π)

theorem isCocycle_rankNCap : ((sq n X S).tot (X.sys 𝒞 A)).IsCocycle (X.sys 𝒞 A) Prod.fst forget (dimX K n) (rankNCap X S c) ∧
    (X.corr n 𝒞 A).cap (X.sys 𝒞 A) forget (dimX K n) (push c) ∘ₗ Sys.map _ _ id (rankNKernel R X S) =
      ((sq n X S).tot (X.sys 𝒞 A)).cap _ forget (dimX K n) (rankNCap X S c) := by
  have P := pairing (π := π) z hA
  have := (X.isCocycle_push (g := dimX K n) P.base z.ker).comp (isMap_rankNKernel z hA).isCocycle (valid_sq.tot P.base) P.valid P.base
  rwa [Sys.cap_eq_map, show (cup 0 (fun s => push c (s.map id)) fun _ => rankNKernel (W := W) R X S) = rankNCap X S c by ext; simp [cup, rankNCap]] at this

theorem exists_sq : ∃ F, (sq n X S).IsLift (X.sys 𝒞 A).act (dimX K n) F ∧
    X.zeta S c 1 (X.sys 𝒞 A) = Sys.cap _ _ forget (dimX K n) (rankNCap X S c) ∘ₗ (sq n X S).real _ F := by
  have hf := X.isFund n n
  have fr := ZetaPairing.framed (T := S) (U := cong p K n) (π := π) (A := A) X
  have key : ∀ Φ Φ', (ZetaPairing.scal n X S).sys (fib K n n) (X.sys 𝒞 A) = Φ → (ZetaPairing.scal n X S).fibre R (fib K n n) = Φ' →
      ∃ F, Φ.IsUnitLift (X.sys 𝒞 A).act id (dimX K n) F ∧
        (∀ j, Sys.map _ Φ' Prod.fst id (F [j]) = (fib K n n).cls (X.fund n n) ((ZetaPairing.scal n X S).ℓ j.g) Φ'.of fun _ => 1) ∧
        ZetaPairing.pull X S A 1 𝒞 = Sys.pairing Φ _ _ (ZetaPairing.pair X S 1) F := by
    rintro _ _ rfl rfl
    obtain ⟨τ, hτ, -⟩ := (ZetaPairing.scal n X S).isCarrier hf fr
    exact ⟨_, ((ZetaPairing.scal n X S).isLift hf.1 fr hτ).unitLift (o := 1) hτ (fun _ => Scal.mem_base.2 fun _ _ _ => trivial) fun _ => rfl,
      fun j => (ZetaPairing.scal n X S).map_lift hf.1 fr trivial 1, rfl⟩
  obtain ⟨F, l, cl, eq⟩ := key _ ((sq n X S).fibre R (sq n X S).V) (sys_eq _) (by simp only [Scal.fibre, rep_eq, scal_fns_eq_sch_offS]; rfl)
  have loc : (sq n X S).IsLoc _ _ F := ⟨l.nil, l.deg, l.mem, l.eqv⟩
  have P := pairing (π := π) z hA
  refine ⟨F, ⟨loc, l.closed, fun j m => ?_⟩, ?_⟩
  · have so := (ZetaPairing.scal n X S).isSoft (R := R) j.g
    have se := (ZetaPairing.scal n X S).isSection j.g (1 : R)
    rw [rep_eq, scal_fns_eq_sch_offS] at so se
    rw [show (ZetaPairing.scal n X S).mv.comp (.inl _ _) = (sq n X S).mv from MonoidHom.ext fun _ => Equiv.ext (by simp [Scal.mv, CorrespondenceFibre₃.mv, ZetaPairing.scal])] at so
    have k (m : GA K n) : ∃ y, Sys.map _ ((sq n X S).fibre R ⊥) Prod.fst (fun h y => h (y * m)) (F [j]) =
        (fib K n n).cls (X.fund n n) (fun a : GA K n => a • (cong p K n : Set (GA K n))) (Sys.of _) (fun _ => (1 : R)) + d y := by
      obtain ⟨y, e⟩ := (cls_pre (mv := (sq n X S).mv) (mv' := (sq n X S).mv) (· * m) (fun γ y => mul_assoc (X.emb γ) y m)
        (fun h k => by simpa using translate_mem_schwartzOnQuotient (V' := ⊥) k 1 (h := m) (by simp [-Subgroup.mem_map])) hf.1 so
        ((sq n X S).soft bot_le (Lc.isOpen_cong (p := p)) (X.coset_good Lc.isOpen_cong le_rfl)) se ⟨0, (cl j).trans (by rw [map_zero]; exact (add_zero _).symm)⟩).2
      exact ⟨y, (map_map (CorrespondenceFibre₃.isMap_right (C := sq n X S) (V' := ⊥) m (by simp [-Subgroup.mem_map])) CorrespondenceFibre₃.isMap_fst (F [j])).symm.trans e⟩
    obtain ⟨x, hx⟩ := k m
    obtain ⟨y, hy⟩ := k 1
    simp only [mul_one] at hy
    exact ⟨x - y, by rw [Function.id_def, hx, hy, map_sub]; abel⟩
  · rw [ZetaPairing.zeta_eq π z subset_rfl hA, ← (isCocycle_rankNCap π z hA).2, LinearMap.comp_assoc, eq, P.pairing_eq (fun _ _ => le_rfl) l.1]
    refine congrArg _ (Sys.hom_ext fun s _ f m => ?_)
    rw [Sys.real, (P.isCo_real (fun _ _ => le_rfl) (fun _ => le_rfl) l.1).desc_of m, LinearMap.comp_apply,
      valid_sq.real_of (𝒮 := 𝒞) P.base (fun _ => rfl) loc m, map_map (isMap_rankNKernel z hA) (CorrespondenceFibre₃.isMap_tens P.base fun _ => m), ← funext (rankNKernel_tens z hA m)]
    rfl

end ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftLevi
