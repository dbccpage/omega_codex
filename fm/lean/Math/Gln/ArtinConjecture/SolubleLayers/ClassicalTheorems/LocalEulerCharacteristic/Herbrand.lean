import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Devissage
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.AdditiveFunctions
noncomputable section
namespace ArtinSoluble.LocEuler
open Filter Topology Function HerbrandAdditiveFunctions
variable {G M X Y B R Ω : Type} [Group G] [AddCommGroup M] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup B]
  [AddCommGroup R] [AddCommGroup Ω] {S N : Subgroup G} [nN : N.Normal] {p : ℕ} [hp : Fact p.Prime]

theorem exists_module (β : Act G B) (h : ∀ n ∈ N, ∀ b, β n b = b) :
    ∃ _ : Module (IntegralGroupRing (G ⧸ N)) B, ∀ (g : G) b, o (g : G ⧸ N) • b = β g b := by
  let f : Representation ℤ (G ⧸ N) B := QuotientGroup.lift N β.toEnd fun n hn => β.mem_ker.2 (h n hn)
  exact ⟨.compHom B f.asAlgebraHom.toRingHom, fun g b => congr($(f.asAlgebraHom_of g) b)⟩

def modAct (N : Subgroup G) [N.Normal] (Y : Type) [AddCommGroup Y] [Module (IntegralGroupRing (G ⧸ N)) Y] : Act G Y :=
  ⟨fun g => DistribSMul.toAddMonoidHom Y (o (g : G ⧸ N)), by simp, by simp [mul_smul]⟩

@[simp] theorem modAct_apply [Module (IntegralGroupRing (G ⧸ N)) Y] (g y) : modAct N Y g y = o (g : G ⧸ N) • y := rfl

section
variable (hN : ¬ p ∣ N.index) {ρ : Act G M} (hM : ∀ m : M, p • m = 0) (hρ : ∀ n ∈ N, ∀ m, ρ n m = m)

theorem card_eqv_ne [Finite M] [Finite Y] (α : G → Y →+ Y) : Nat.card (eqv ρ α) ≠ 0 :=
  have := DFunLike.finite (M →+ Y)
  Nat.card_pos.ne'

omit hp in
theorem quot_eq (ρ : Act G M) [Module (IntegralGroupRing (G ⧸ N)) B] (y : G → Y →+ Y) (κ : B →+ Y) (s : Surjective κ)
    (k : ∀ b, κ b = 0 ↔ ∃ z, p • z = b) (e : ∀ (g : G) b, κ (o (g : G ⧸ N) • b) = y g (κ b)) :
    (Finite (B ⧸ lS (G ⧸ N) p B) ↔ Finite Y) ∧ Nat.card (eqv ρ (modAct N (B ⧸ lS (G ⧸ N) p B))) = Nat.card (eqv ρ y) := by
  let f : B ⧸ lS (G ⧸ N) p B →+ Y := QuotientAddGroup.lift (lS (G ⧸ N) p B).toAddSubgroup κ fun b h => (k b).2 (mem_multiplesSubmodule₂.1 h)
  have q := Submodule.Quotient.mk_surjective (lS (G ⧸ N) p B)
  have b : Bijective f := ⟨(injective_iff_map_eq_zero _).2 (q.forall.2 fun b h =>
    (Submodule.Quotient.mk_eq_zero _).2 (mem_multiplesSubmodule₂.2 ((k b).1 h))), fun y => q.exists.2 (s y)⟩
  exact ⟨b.finite_iff, card_eqv_congr _ f b.1 (fun g => q.forall.2 (e g)) fun _ _ => b.2 _⟩

variable [Finite M]
include hN hM hρ

theorem isAdd (q : ℕ) : IsAdditiveOnShortExact (Γ := G ⧸ N) p fun Y _ _ => ((Nat.card (eqv ρ (modAct N Y))).factorization q : ℤ) := by
  intro X Y Z _ _ _ _ _ _ f g _ hY hf ex hg
  have := Finite.of_injective _ hf
  have := Finite.of_surjective _ hg
  have : N.FiniteIndex := ⟨fun e => hN (by simp [e])⟩
  have := Fintype.ofFinite (G ⧸ N)
  let a : eqv ρ (modAct N X) → eqv ρ (modAct N Y) := fun x => ⟨f.toAddMonoidHom.comp x.1, fun g m => by simp [x.2 g m]⟩
  let b : eqv ρ (modAct N Y) →+ eqv ρ (modAct N Z) :=
    .mk' (fun x => ⟨g.toAddMonoidHom.comp x.1, fun g m => by simp [x.2 g m]⟩) fun _ _ => by ext; simp
  beta_reduce
  rw [card_exact a b, AddMonoidHom.range_eq_top.2, AddSubgroup.card_top, Nat.factorization_mul (card_eqv_ne _) (card_eqv_ne _)]
  · rfl
  · intro x
    obtain ⟨s, hs⟩ : ∃ s : Z →+ Y, ∀ z, g (s z) = z := by
      have := AddCommGroup.zmodModule hY
      have := AddCommGroup.zmodModule (n := p) (G := Z) (hg.forall.2 fun y => by rw [← map_nsmul, hY, map_zero])
      obtain ⟨s, hs⟩ := (g.toAddMonoidHom.toZModLinearMap p).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
      exact ⟨s.toAddMonoidHom, fun z => congr($hs z)⟩
    obtain ⟨F, hF, e⟩ := exists_trace (H := N) ρ (modAct N Y) (s.comp x.1) fun n hn m => by
      simp [hρ n hn, (QuotientGroup.eq_one_iff n).2 hn]
    obtain ⟨k, hk⟩ := exists_inv hN hM
    refine ⟨k • ⟨F, hF⟩, Subtype.ext (AddMonoidHom.ext fun m => ?_)⟩
    have : g (F m) = x.1 (N.index • m) := by
      have (c : G) : g (modAct N Y c (s.comp x.1 (ρ c⁻¹ m))) = x.1 m := by simpa [hs] using (x.2 c (ρ c⁻¹ m)).symm
      simp only [e, map_sum, this]; simp [Subgroup.index]
    change g (k • F m) = _
    rw [map_zsmul, this, ← map_zsmul, hk]
  · exact fun x y e => Subtype.ext (AddMonoidHom.ext fun m => hf congr($e.1 m))
  · refine fun x => ⟨fun e => ?_, fun ⟨y, e⟩ => e ▸ Subtype.ext (AddMonoidHom.ext fun m => ex.apply_apply_eq_zero _)⟩
    obtain ⟨F, hF : ∀ m, f (F m) = _⟩ := exists_lift f.toAddMonoidHom hf x.1 fun m => (ex _).1 congr($e.1 m)
    exact ⟨⟨F, fun g m => hf (by simp [hF, x.2 g m])⟩, Subtype.ext (AddMonoidHom.ext hF)⟩

theorem herbrand [Finite R] (hR : ∀ x : R, p • x = 0) {β : Act G B} (hβ : ∀ n ∈ N, ∀ b, β n b = b) {r : G → R →+ R} {U ϖ lg}
    (u : UnitData p β r U ϖ lg) (y : G → Y →+ Y) (κ : B →+ Y) (s : Surjective κ) (k : ∀ b, κ b = 0 ↔ ∃ z, p • z = b)
    (e : ∀ g b, κ (β g b) = y g (κ b)) :
    Nat.card (eqv ρ y) = Nat.card (eqv ρ β) * Nat.card (eqv ρ (Act.triv G (ZMod p))) * Nat.card (eqv ρ r) := by
  obtain ⟨_, eB⟩ := exists_module β hβ
  obtain ⟨_, eU⟩ := exists_module (N := N) (β.sub u.stable) fun n hn b => Subtype.ext (hβ n hn b)
  obtain ⟨_, eZ⟩ := exists_module (N := N) (.triv G ℤ) fun _ _ _ => rfl
  let f₀ : U × ℤ →+ B := U.subtype.coprod (zmultiplesHom B ϖ)
  have lin (a : IntegralGroupRing (G ⧸ N)) (x) : f₀ (a • x) = a • f₀ x := by
    refine MonoidAlgebra.induction_on (motive := fun a => f₀ (a • x) = a • f₀ x) a (QuotientGroup.mk_surjective.forall.2 fun g => ?_)
      (fun a b h k => by simp only [add_smul, map_add, h, k]) fun n a h => by simp only [smul_assoc, map_zsmul, h]
    change ((o (g : G ⧸ N) • x.1 : U) : B) + (o (g : G ⧸ N) • x.2) • ϖ = o (g : G ⧸ N) • (x.1 + x.2 • ϖ : B)
    rw [eU, eZ, eB, map_add, map_zsmul, u.fixed]; rfl
  let f : U × ℤ →ₗ[IntegralGroupRing (G ⧸ N)] B := ⟨f₀, lin⟩
  have hf : Injective f := (injective_iff_map_eq_zero _).2 fun x (h : (x.1 : B) + x.2 • ϖ = 0) => by
    have := u.indep x.2 (eq_neg_of_add_eq_zero_right h ▸ neg_mem x.1.2)
    exact Prod.ext (by simpa [this] using h) this
  have : Finite (B ⧸ f.range) := by
    obtain ⟨t, ft, ht⟩ := u.finite
    have := ft.to_subtype
    refine .of_surjective (fun x : t => f.range.mkQ x) (f.range.mkQ_surjective.forall.2 fun b => ?_)
    obtain ⟨y, hy, n, h⟩ := ht b
    exact ⟨⟨y, hy⟩, ((Submodule.Quotient.eq f.range (x := b) (y := y)).2 ⟨(⟨_, h⟩, n), show b - n • ϖ - y + n • ϖ = b - y by abel⟩).symm⟩
  have qB := quot_eq (N := N) ρ y κ s k fun g b => by rw [eB, e]
  let l : U →+ R := .mk' (fun x => lg x) fun a b => u.add a a.2 b b.2
  have qU := quot_eq (N := N) (p := p) ρ r l (fun x => (u.surj x).elim fun a h => ⟨⟨a, h.1⟩, h.2⟩)
    (fun b => ⟨fun h => (u.ker b b.2 h).elim fun w h => ⟨⟨w, h.1⟩, Subtype.ext h.2⟩, fun ⟨z, h⟩ => by rw [← h, map_nsmul, hR]⟩)
    fun g b => by rw [eU]; exact u.equiv g b b.2
  have qZ := quot_eq (N := N) (p := p) ρ (Act.triv G (ZMod p)) (Int.castAddHom _) ZMod.intCast_surjective
    (fun b => (ZMod.intCast_zmod_eq_zero_iff_dvd b p).trans (exists_congr fun _ => eq_comm)) fun g b => by rw [eZ]; rfl
  have : Subsingleton (tS (G ⧸ N) p U) := subsingleton_of_forall_eq 0 fun x =>
    Subtype.ext (Subtype.ext (u.free _ x.1.2 (congrArg Subtype.val (mem_torsionBySubmodule₂.1 x.2))))
  have : Subsingleton (tS (G ⧸ N) p ℤ) := subsingleton_of_forall_eq 0 fun x => by simpa [hp.1.ne_zero] using mem_torsionBySubmodule₂.1 x.2
  have fU : HasFiniteQuotientAndTorsion (G ⧸ N) p U := ⟨qU.1.2 ‹_›, inferInstance⟩
  have fZ : HasFiniteQuotientAndTorsion (G ⧸ N) p ℤ := ⟨qZ.1.2 inferInstance, inferInstance⟩
  have fP := HasFiniteQuotientAndTorsion.mid (LinearMap.inl _ U ℤ) (LinearMap.snd _ U ℤ) LinearMap.inl_injective .inl_snd Prod.snd_surjective fU fZ
  have := qB.1.1 (HasFiniteQuotientAndTorsion.mid f _ hf f.exact_map_mkQ_range f.range.mkQ_surjective fP hasFiniteQuotientAndTorsion_of_finite).1
  have := (HasFiniteQuotientAndTorsion.mid f _ hf f.exact_map_mkQ_range f.range.mkQ_surjective fP hasFiniteQuotientAndTorsion_of_finite).2
  rw [← card_eqv_congr ρ (α := modAct N (tS (G ⧸ N) p B)) (β := β) (Submodule.subtype _).toAddMonoidHom Subtype.val_injective
    (fun g x => eB g x) fun F m => ⟨⟨F m, mem_torsionBySubmodule₂.2 (by rw [← map_nsmul, hM, map_zero])⟩, rfl⟩]
  refine Nat.eq_of_factorization_eq (card_eqv_ne _) (by simp [card_eqv_ne]) fun q => ?_
  have d := isAdd hN hM hρ q
  have h := d.add f _ hf f.exact_map_mkQ_range f.range.mkQ_surjective fP hasFiniteQuotientAndTorsion_of_finite
  rw [d.hfin _ (B ⧸ f.range) rfl,
    d.add (LinearMap.inl _ U ℤ) (LinearMap.snd _ U ℤ) LinearMap.inl_injective .inl_snd Prod.snd_surjective fU fZ] at h
  have z1 := d.sub (tS (G ⧸ N) p U)
  have z2 := d.sub (tS (G ⧸ N) p ℤ)
  simp only [hh, qB.2, qU.2, qZ.2] at h z1 z2
  rw [Nat.factorization_mul (by simp [card_eqv_ne]) (card_eqv_ne _), Nat.factorization_mul (card_eqv_ne _) (card_eqv_ne _)]
  simp only [Finsupp.add_apply]; omega

omit nN in
theorem card_eqv_triv : Nat.card (eqv ρ (Act.triv G (ZMod p))) = Nat.card (ρ.fix ⊤) := by
  have : N.FiniteIndex := ⟨fun e => hN (by simp [e])⟩
  have := Fintype.ofFinite (G ⧸ N)
  obtain ⟨k, hk⟩ := exists_inv hN hM
  obtain ⟨a, ha, ea⟩ := exists_trace (H := N) (.triv G M) ρ (.id M) fun n hn m => (hρ n hn m).symm
  let e : M →+ ρ.fix ⊤ := k • a.codRestrict (ρ.fix ⊤) fun m g _ => (ha g m).symm
  have e1 (f : eqv ρ (Act.triv G (ZMod p))) (m) : f.1 (e m) = f.1 m := by
    change f.1 (k • a m) = _
    conv_rhs => rw [← hk m]
    simp [ea, f.2 _ _, Subgroup.index]
  have e2 (m : ρ.fix ⊤) : e m = m := Subtype.ext <| by
    refine Eq.trans (congrArg (k • ·) (show a m = _ from ?_)) (hk m)
    simp [ea, m.2 _ trivial, Subgroup.index]
  rw [← card_hom_zmod (M := ρ.fix ⊤) (n := p) fun m => Subtype.ext (hM m)]
  refine Nat.card_eq_of_bijective (fun f => f.1.comp (AddSubgroup.subtype _)) ⟨fun f g h => ?_, fun f => ?_⟩
  · ext m; rw [← e1 f, ← e1 g]; exact congr($h (e m))
  · obtain ⟨F, hF, eF⟩ := exists_trace (H := N) ρ (.triv G (ZMod p)) (f.comp e) fun n hn m => by simp [hρ n hn]
    refine ⟨k • ⟨F, hF⟩, AddMonoidHom.ext fun m => ?_⟩
    conv_rhs => rw [← show k • N.index • m = m from Subtype.ext (hk m)]
    simp [eF, m.2 _ trivial, e2, Subgroup.index]
end

theorem card_eqv_reg [S.FiniteIndex] (le : N ≤ S) (ρ : Act S M) (hρ : ∀ n : S, ↑n ∈ N → ∀ m, ρ n m = m) :
    Nat.card (eqv ρ fun s : S => reg Y ((s : G) : G ⧸ N)) = Nat.card (M →+ Y) ^ S.index := by
  rw [← card_coind (ρ.hom (.triv S Y))]
  refine Nat.card_eq_of_bijective (fun F => ⟨fun g => .mk' (fun m => F.1 m g) (by simp), fun s g => by
    ext m; simp [F.2 _ _, reg]⟩) ⟨fun F F' e => ?_, fun f => ?_⟩
  · ext m q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact congr($e.1 g m)
  · have e (g : G) (m) : f.1 (g : G ⧸ N).out m = f.1 g m := by
      have h : (g : G ⧸ N).out / g ∈ N := QuotientGroup.eq_iff_div_mem.1 (Quotient.out_eq _)
      simpa [hρ ⟨_, le h⟩⁻¹ (inv_mem h)] using congr($(f.2 ⟨_, le h⟩ g) m)
    refine ⟨⟨.mk' (fun m q => f.1 q.out m) (fun _ _ => by ext; simp), fun s m => ?_⟩, by ext g m; exact e g m⟩
    refine funext (QuotientGroup.mk_surjective.forall.2 fun g => (e g _).trans (Eq.trans ?_ (e (↑s⁻¹ * g) m).symm))
    rw [f.2]; simp

variable [TopologicalSpace G] [IsTopologicalGroup G]

def chars (p : ℕ) (N : Subgroup G) (Ω : Type) [AddCommGroup Ω] : AddSubgroup (N → Ω) :=
  Z (.triv N Ω) ⊓ (nsmulAddMonoidHom p).ker

def charAct (α : Act G Ω) (g : G) : chars p N Ω →+ chars p N Ω :=
  .mk' (fun k => ⟨fun n => α g (k.1 (MulAut.conjNormal g⁻¹ n)), ⟨fun a b => by simp only [map_mul, k.2.1.1, map_add, Act.triv_apply],
    ((Continuous.tendsto' (f := MulAut.conjNormal (H := N) g⁻¹)
      (((IsTopologicalGroup.continuous_conj g⁻¹).comp continuous_subtype_val).subtype_mk _) 1 1 (map_one _)).eventually
        k.2.1.2).mono fun n h => by simp only [h, map_zero]⟩,
    funext fun n => (map_nsmul _ _ _).symm.trans ((congrArg (α g) (congrFun (show p • k.1 = 0 from k.2.2) _)).trans (map_zero _))⟩)
    fun _ _ => by ext; simp

theorem card_Z_base (hO : IsOpen (N : Set G)) (le : N ≤ S) (hN : ¬ p ∣ N.relIndex S) (α : Act G Ω) {ρ : Act S M} (sm : ρ.IsSmoothAction)
    (hM : ∀ m : M, p • m = 0) (hρ : ∀ n : S, ↑n ∈ N → ∀ m, ρ n m = m) [Finite (M →+ Ω)]
    (bi : Bijective (AddMonoidHom.eval (M := M) (N := Ω))) :
    Nat.card (Z ρ) = Nat.card sm.d.range * Nat.card (eqv (ρ.hom (α.res S)) fun s : S => charAct (p := p) (N := N) α s) := by
  let i := Subgroup.inclusion le
  have hi (n : N) := hρ (i n) n.2
  have sw (s : S) (n : N) : i n * s = s * i (MulAut.conjNormal (s : G)⁻¹ n) := Subtype.ext (by simp [i, mul_assoc])
  have sep {a b : M} (h : ∀ y : M →+ Ω, y a = y b) : a = b := bi.1 (AddMonoidHom.ext h)
  obtain ⟨r, hr⟩ : ∃ r : Z ρ →+ eqv (ρ.hom (α.res S)) fun s : S => charAct (p := p) (N := N) α s,
      ∀ c y n, ((r c).1 y).1 n = y (c.1 (i n)) := by
    refine ⟨.mk' (fun c => ⟨.mk' (fun y => ⟨fun n => y (c.1 (i n)), ⟨fun a b => ?_, ?_⟩, funext fun n => ?_⟩) fun _ _ => rfl,
      fun s y => ?_⟩) fun _ _ => ?_, fun _ _ _ => rfl⟩
    · simp [Z.mul, hi]
    · exact ((Continuous.tendsto' (f := i) (continuous_inclusion le) 1 1 rfl).eventually c.2.2).mono fun n h => by simp [h]
    · exact (map_nsmul y _ _).symm.trans (by rw [hM, map_zero]; rfl)
    · refine Subtype.ext (funext fun n => congrArg (α s) (congrArg y ?_))
      have := congrArg c.1 (sw s n)
      rw [Z.mul, Z.mul, hi, add_comm, add_right_inj] at this
      rw [this, ρ.inv_apply]
    · ext y n; exact y.map_add _ _
  rw [card_exact (Subtype.val : sm.d.range → _) r Subtype.val_injective, (AddMonoidHom.range_eq_top (f := r)).2, AddSubgroup.card_top]
  · intro F
    obtain ⟨f, hf⟩ : ∃ f : N → M, ∀ (y : M →+ Ω) n, y (f n) = (F.1 y).1 n := by
      choose f hf using fun n : N => bi.2 (.mk' (fun y => (F.1 y).1 n) (by simp))
      exact ⟨f, fun y n => congr($(hf n) y)⟩
    have f1 (a b) : f (a * b) = f a + f b := sep fun y => by simpa [hf] using (F.1 y).2.1.1 a b
    have f2 (s : S) (n) : ρ s⁻¹ (f n) = f (MulAut.conjNormal (s : G)⁻¹ n) := sep fun y => by
      have : (F.1 (ρ.hom (α.res S) s y)).1 n = α s ((F.1 y).1 _) := congr($(F.2 s y).1 n)
      simpa [← hf] using congrArg (α (s : G)⁻¹) this
    have f3 : ∀ᶠ n in 𝓝 1, f n = 0 := (eventually_all.2 fun y => (F.1 y).2.1.2).mono fun n h => sep fun y => by simp [hf, h]
    obtain ⟨u, u1⟩ : ∃ u : S → M, ∀ n s, u (i n * s) = f n + u s :=
      ⟨fun s => f (retr N s), fun n s => (congrArg f (retr_mul n s)).trans (f1 _ _)⟩
    have u2 (s : S) (n) : u (s * i n) = ρ s (f n) + u s := by
      obtain ⟨n, rfl⟩ := (MulAut.conjNormal (H := N) (s : G)⁻¹).surjective n
      rw [← sw, u1, ← f2, ρ.apply_inv]
    have : (N.subgroupOf S).FiniteIndex := ⟨fun e => hN (by simp [Subgroup.relIndex, e])⟩
    have := Fintype.ofFinite (S ⧸ N.subgroupOf S)
    let c (g : S) := ∑ q : S ⧸ N.subgroupOf S, (u (g * q.out) - ρ g (u q.out))
    have c1 (n) : c (i n) = N.relIndex S • f n := by
      simp only [c, u1, hi, add_sub_cancel_right]; simp [Subgroup.relIndex, Subgroup.index]
    obtain ⟨k, hk⟩ := exists_inv hN hM
    refine ⟨k • (⟨c, fun a b => ?_, ?_⟩ : Z ρ), ?_⟩
    · have := sum_out (H := N.subgroupOf S) (fun x => u (a * x) - ρ a (u x)) (fun g n hn => by
        rw [show n = i ⟨n, hn⟩ from rfl]; simp [← mul_assoc, u2]) b
      simp only [c, ← this]; simp [mul_assoc]
    · filter_upwards [(continuous_subtype_val.tendsto (1 : S)) (hO.isOpenMap_subtype_val.image_mem_nhds f3)]
      rintro s ⟨n, h : f n = 0, e⟩
      rw [← show i n = s from Subtype.ext e, c1, h, smul_zero]
    · ext y n
      rw [hr, ← hf, ← hk (f n), ← c1]; rfl
  · refine fun c => ⟨fun e => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := exists_bd hN hM c.1 c.2.1 fun n hn => sep fun y =>
        (hr c y ⟨n, hn⟩).symm.trans (by simp [e])
      exact ⟨⟨c, m, Subtype.ext (funext fun g => (hm g).symm)⟩, rfl⟩
    · rintro ⟨⟨_, m, rfl⟩, rfl⟩
      ext y n; simp [hr, hi]

theorem psi_base [S.FiniteIndex] (hO : IsOpen (N : Set G)) (le : N ≤ S) (hN : ¬ p ∣ N.relIndex S) (α : Act G Ω)
    (ζ : ZMod p →+ Ω) (z1 : Injective ζ) (z2 : ∀ x, p • x = 0 → ∃ a, ζ a = x)
    {β : Act G B} (hβ : ∀ n ∈ N, ∀ b, β n b = b) {j} (j0 : j ∈ eqv β α) (j1 : Injective j) (j2 : ∀ x, p • x = 0 → ∃ b, j b = x)
    [Finite R] (hR : ∀ x : R, p • x = 0) {U ϖ lg} (u : UnitData p β (fun g : G => reg R (g : G ⧸ N)) U ϖ lg)
    (κ : B →+ chars p N Ω) (k0 : ∀ g b, κ (β g b) = charAct α g (κ b)) (k1 : Surjective κ) (k2 : ∀ b, κ b = 0 ↔ ∃ z, p • z = b)
    [Finite M] (ρ : Act S M) (hM : ∀ m : M, p • m = 0) (hρ : ∀ n : S, ↑n ∈ N → ∀ m, ρ n m = m) :
    psi (α.res S) ρ = Nat.card (M →+ R) ^ S.index := by
  have kill {X : Type} [AddCommGroup X] (h : ∀ m : X, p • m = 0) (f : X →+ Ω) (m) : p • f m = 0 := by
    rw [← map_nsmul, h, map_zero]
  have card {X : Type} [AddCommGroup X] [Finite X] (h : ∀ m : X, p • m = 0) : Nat.card (X →+ Ω) = Nat.card X :=
    (Nat.card_eq_of_bijective ζ.comp ⟨fun f g e => AddMonoidHom.ext fun m => z1 congr($e m), fun f =>
      (exists_lift ζ z1 f fun m => z2 _ (kill h f m)).imp fun _ h => AddMonoidHom.ext h⟩).symm.trans (card_hom_zmod h)
  have hM' (y : M →+ Ω) : p • y = 0 := AddMonoidHom.ext (kill hM y)
  have := Nat.finite_of_card_ne_zero ((card hM).trans_ne Nat.card_pos.ne')
  have := Nat.finite_of_card_ne_zero ((card hM').trans_ne Nat.card_pos.ne')
  have bi : Bijective (AddMonoidHom.eval (M := M) (N := Ω)) := Injective.bijective_of_nat_card_le
    ((injective_iff_map_eq_zero _).2 fun m e => PoitouTate₃.eq_zero_of_hom hM m fun f =>
      z1 (Eq.trans congr($e (ζ.comp f)) ζ.map_zero.symm)) (by rw [card hM', card hM])
  have sm : ρ.IsSmoothAction := ((continuous_subtype_val.tendsto (1 : S)).eventually (hO.mem_nhds N.one_mem)).mono hρ
  have hρ' : ∀ n ∈ N.subgroupOf S, ∀ y, ρ.hom (α.res S) n y = y := fun n hn y => AddMonoidHom.ext fun m => by
    obtain ⟨b, e⟩ := j2 _ (kill hM y m)
    rw [Act.hom_apply, hρ n⁻¹ (N.inv_mem hn), ← e, Act.res_apply, ← j0, hβ n hn]
  have : N.FiniteIndex := ⟨Subgroup.relIndex_mul_index le ▸ mul_ne_zero (fun e => hN (by simp [e])) Subgroup.FiniteIndex.index_ne_zero⟩
  have h := herbrand (N := N.subgroupOf S) hN hM' hρ' (R := G ⧸ N → R) (fun f => funext fun _ => hR _) (β := β.res S)
    (fun n hn => hβ n hn) (r := fun s => reg R ((s : G) : G ⧸ N)) (U := U) (ϖ := ϖ) (lg := lg)
    ⟨fun g => u.stable g, fun g => u.equiv g, u.add, u.surj, u.ker, u.free, fun g => u.fixed g, u.indep, u.finite⟩
    (fun s : S => charAct α s) κ k1 k2 fun g => k0 g
  have e1 : (ρ.hom (α.res S)).fix ⊤ = eqv ρ (α.res S) := AddSubgroup.ext fun y =>
    ⟨fun h g m => by simpa using congr($((h g trivial).symm) (ρ g m)), fun h g _ => by ext m; simp [h _ _]⟩
  have e2 : Nat.card sm.d.ker = Nat.card (eqv (ρ.hom (α.res S)) (α.res S)) := by
    refine Nat.card_congr ((Equiv.ofBijective _ bi).subtypeEquiv fun m => ⟨fun (h : sm.d m = 0) g y => ?_, fun h => ?_⟩)
    · exact congrArg (α g) (congrArg y (sub_eq_zero.1 congr($h.1 g⁻¹)))
    · refine Subtype.ext (funext fun g => sub_eq_zero.2 (bi.1 (AddMonoidHom.ext fun y => ?_)))
      simpa using congrArg (α g) (h g⁻¹ y)
  have e3 : Nat.card ((M →+ Ω) →+ R) = Nat.card (M →+ R) := by
    have := AddCommGroup.zmodModule hM
    have := AddCommGroup.zmodModule hM'
    refine Nat.card_congr (LinearEquiv.ofFinrankEq (R := ZMod p) (M →+ Ω) M ?_).toAddEquiv.addMonoidHomCongrLeft.toEquiv
    exact Nat.pow_right_injective (Finite.one_lt_card (α := ZMod p)) (by simp only [← Module.natCard_eq_pow_finrank, card hM])
  rw [card_eqv_triv (N := N.subgroupOf S) hN hM' hρ', card_eqv_reg le _ hρ', e1, e3,
    card_eqv_congr _ (α := β.res S) (β := α.res S) j j1 (fun g => j0 g) fun f m => j2 _ (kill hM' f m), ← e2] at h
  rw [psi, card_Z_base hO le hN α sm hM hρ bi, h, div_div, div_eq_iff (mod_cast mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'),
    ← sm.d.ker.card_mul_index, AddSubgroup.index_ker]
  push_cast; ring

end ArtinSoluble.LocEuler
