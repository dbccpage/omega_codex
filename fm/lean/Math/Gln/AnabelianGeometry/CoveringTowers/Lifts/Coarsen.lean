import Gln.AnabelianGeometry.CoveringTowers.Lifts.Basic
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Coprime
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Kernel

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifts

open scoped commutatorElement

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {S : System X} {N₁ N : Cover X} [N₁.subgroup.Normal] [N.subgroup.Normal]
  {Y : ProfiniteGrp.{0}}

theorem Stage.coord_conj_of_pow (hp : Odd p) (s : Stage S N Y) (y : Y) (e : N.normalizer)
    (hy : s.proj y = e.1) : ∃ c : ℤ_[p]ˣ, (e.1 ^ p ∈ N.subgroup → c = 1) ∧ ∀ x, s.proj x = 1 →
      s.coord (y * x * y⁻¹) = (c : ℤ_[p]) • (S.action N).rep e (s.coord x) := by
  obtain ⟨c, -, hc⟩ := s.coord_conj y e hy
  refine ⟨c, fun he => Units.ext (eq_one_of_pow_prime hp ?_), hc⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : (S.complex N).module)
  obtain ⟨x, hx, hxv⟩ := s.coord_surjective ((S.action N).rep (e ^ p)⁻¹ v)
  have hpow (n : ℕ) : s.coord (y ^ n * x * (y ^ n)⁻¹) =
      (c : ℤ_[p]) ^ n • (S.action N).rep (e ^ n) (s.coord x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show y ^ (n + 1) * x * (y ^ (n + 1))⁻¹ = y * (y ^ n * x * (y ^ n)⁻¹) * y⁻¹ by group,
        hc _ (by simp [hx]), ih, map_smul, pow_succ', pow_succ', mul_smul, map_mul]
      rfl
  obtain ⟨c', h₁, hc'⟩ := s.coord_conj (y ^ p) (e ^ p) (by simp [hy])
  have := hc' x hx
  rw [hpow, h₁ he, hxv, Representation.self_inv_apply] at this
  exact smul_left_injective _ hv this

theorem Stage.exists_coarsening (h : Standing ρ X) (s : Stage S N₁ Y) (hle : N₁.subgroup ≤ N.subgroup)
    (hab : derived N.subgroup 1 ≤ N₁.subgroup) (hpow : ∀ x ∈ N.subgroup, x ^ p ∈ N₁.subgroup)
    (φ : SurfaceGroup p g →ₜ* Y) (hφ : φ.toMonoidHom.range = above s.proj X.kernel) :
    ∃ s' : Stage S N Y, ∀ y (e : X.group), s.proj y = e → s'.proj y = e := by
  obtain ⟨f, hf⟩ := S.transition N₁ N hle
  have := f.finite
  obtain ⟨π, hπ⟩ : ∃ π : Y →ₜ* X.group ⧸ derived N.subgroup 1, ∀ y (e : X.group),
      s.proj y = e → π y = e :=
    ⟨(Profinite.quotientLift (derived N₁.subgroup 1) (Profinite.quotientMap (derived N.subgroup 1))
      fun x hx => (QuotientGroup.eq_one_iff x).2 (derived_mono hle 1 hx)).comp s.proj,
      fun y e hy => by rw [ContinuousMonoidHom.comp_toFun, hy]; rfl⟩
  have hlift {y} {e : X.group} (hy : π y = e) : ∃ z ∈ derived N.subgroup 1, s.proj y = (e * z :) := by
    obtain ⟨e', he'⟩ := QuotientGroup.mk_surjective (s.proj y)
    exact ⟨e⁻¹ * e', QuotientGroup.eq.1 (hy.symm.trans (hπ _ _ he'.symm)), by simp [he']⟩
  have hsurj : Function.Surjective π := QuotientGroup.mk_surjective.forall.2 fun e =>
    (s.proj_surjective e).imp fun y => hπ y e
  let A (e : X.group) := (S.action N).rep ⟨e, N.mem_normalizer e⟩
  have hA (u : N.subgroup) (v) : A u v = Iwasawa.of p (Layer.mk _ u) • v := S.inner N u v
  obtain ⟨d, hd⟩ : ∃ d : X.group ⧸ derived N₁.subgroup 1 → Iwasawa p (Layer N.subgroup),
      ∀ u : N.subgroup, d u.1 = Iwasawa.of p (Layer.mk _ u) - 1 :=
    ⟨Function.extend (fun u : N.subgroup => (u.1 : X.group ⧸ derived N₁.subgroup 1))
      (fun u => Iwasawa.of p (Layer.mk _ u) - 1) 0, Function.FactorsThrough.extend_apply
      (fun u u' e => by
        rw [Layer.mk_eq_mk_iff.2 (derived_mono hle 1
          (div_eq_mul_inv u.1 u' ▸ QuotientGroup.eq_iff_div_mem.1 e))]) _⟩
  let q (x : Y) := f.hom (s.coord x)
  have hconj (y) (e : X.group) (hy : s.proj y = e) : ∃ c : ℤ_[p]ˣ, (e ∈ N.subgroup → c = 1) ∧
      ∀ x, s.proj x = 1 → q (y * x * y⁻¹) = (c : ℤ_[p]) • A e (q x) := by
    obtain ⟨c, h₁, hc⟩ := s.coord_conj_of_pow h.odd y ⟨e, N₁.mem_normalizer e⟩ hy
    exact ⟨c, fun he => h₁ (hpow e he), fun x hx => by
      simp only [q, A, hc x hx, map_smul, hf e _ (N.mem_normalizer e)]⟩
  have hq : Unique.IsKernelMap s.proj.toMonoidHom (N₁.subgroup.map (QuotientGroup.mk' _)) d q := by
    refine ⟨?_, fun ha hb => by simp only [q, s.coord_mul _ _ ha hb, map_add], ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact commutatorElement_eq_one_iff_commute.1
        ((QuotientGroup.eq_one_iff _).2 (commutator_mem_derived ha hb))
    · rintro y a ⟨e, he, hy⟩ ha
      obtain ⟨c, h₁, hc⟩ := hconj y e hy.symm
      rw [hc a ha, h₁ (hle he), ← hy, QuotientGroup.mk'_apply, hd ⟨e, hle he⟩, hA ⟨e, hle he⟩]
      simp [sub_smul]
  set W := above s.proj N₁.subgroup
  have hker {x} (hx : π x = 1) : x ∈ W ∧ d (s.proj.toMonoidHom x) = 0 := by
    obtain ⟨z, hz, e⟩ := hlift (e := 1) hx
    rw [one_mul] at e
    refine ⟨⟨z, hab hz, e.symm⟩, (congrArg d e).trans ?_⟩
    rw [hd ⟨z, hle (hab hz)⟩, Layer.mk_eq_one_iff.2 hz, map_one, sub_self]
  obtain ⟨a, ha, b, hb, hcop⟩ : ∃ a ∈ W, ∃ b ∈ W, IsRelPrime (d (s.proj a)) (d (s.proj b)) := by
    obtain ⟨t, t', ht⟩ := exists_coprime_pair (S.complex N) (j := Layer.inclusion hle)
      (index_range_inclusion hle hab ▸ (Cover.isOpenIn_of_le hle).relIndex_ne_zero N.isClosed)
    obtain ⟨u, rfl⟩ := Layer.mk_surjective _ t
    obtain ⟨u', rfl⟩ := Layer.mk_surjective _ t'
    obtain ⟨a, ha⟩ := s.proj_surjective u.1
    obtain ⟨b, hb⟩ := s.proj_surjective u'.1
    refine ⟨a, ⟨u, u.2, ha.symm⟩, b, ⟨u', u'.2, hb.symm⟩, ?_⟩
    rw [ha, hb, hd ⟨u, hle u.2⟩, hd ⟨u', hle u'.2⟩]
    simpa using ht _ _ (Polynomial.monic_X_sub_C 1) (Polynomial.monic_X_sub_C 1)
  have hex (x) (hx : π x = 1) : ∃ v, ∀ u ∈ W, q ⁅u, x⁆ = d (s.proj u) • v := by
    have jac {u w} (hu : u ∈ W) (hw : w ∈ W) : d (s.proj u) • q ⁅w, x⁆ = d (s.proj w) • q ⁅u, x⁆ := by
      have := hq.jacobi hu hw (hker hx).1
      rwa [(hker hx).2, zero_smul, sub_zero] at this
    obtain ⟨v, hvb, hva⟩ := ReflexiveModule.exists_eq_smul hcop (jac ha hb)
    exact ⟨v, fun u hu => eq_of_isRelPrime hcop (by rw [jac ha hu, hva, smul_comm])
      (by rw [jac hb hu, hvb, smul_comm])⟩
  choose! c hc using hex
  have huniq {x v} (hx : π x = 1) (hv : ∀ u ∈ W, q ⁅u, x⁆ = d (s.proj u) • v) : c x = v :=
    eq_of_isRelPrime hcop ((hc x hx a ha).symm.trans (hv a ha)) ((hc x hx b hb).symm.trans (hv b hb))
  have cont : ContinuousOn c {x | π x = 1} := by
    have hcont {u} (hu : u ∈ W) : ContinuousOn (fun x => d (s.proj u) • c x) {x | π x = 1} :=
      (f.isSemilinear.continuous.comp_continuousOn (s.continuousOn.comp
        (by fun_prop : Continuous fun x => u * x * u⁻¹ * x⁻¹).continuousOn
        fun x hx => hq.proj_commutator hu (hker hx).1)).congr fun x hx => (hc x hx u hu).symm
    exact (Continuous.isClosedEmbedding
      (f := fun v : (S.complex N).module => (d (s.proj a) • v, d (s.proj b) • v)) (by fun_prop)
      fun v w e => eq_of_isRelPrime hcop (congrArg Prod.fst e) (congrArg Prod.snd e)).continuousOn_iff.2
      ((hcont ha).prodMk (hcont hb))
  have mul (x y) (hx : π x = 1) (hy : π y = 1) : c (x * y) = c x + c y := by
    refine huniq (by simp [hx, hy]) fun u hu => ?_
    have h₁ := hq.proj_commutator hu (hker hy).1
    rw [show ⁅u, x * y⁆ = ⁅u, x⁆ * (x * ⁅u, y⁆ * x⁻¹) by group,
      hq.map_mul (hq.proj_commutator hu (hker hx).1) ((MonoidHom.normal_ker _).conj_mem _ h₁ x),
      hq.map_conj (hker hx).1 h₁, (hker hx).2, zero_smul, add_zero, hc x hx u hu, hc y hy u hu, smul_add]
  have conj (y) (e : X.group) (hy : π y = e) : ∃ l : ℤ_[p]ˣ, (e ∈ N.subgroup → l = 1) ∧
      ∀ x, π x = 1 → c (y * x * y⁻¹) = (l : ℤ_[p]) • A e (c x) := by
    obtain ⟨z, hz, hy⟩ := hlift hy
    obtain ⟨l, h₁, hl⟩ := hconj y _ hy
    refine ⟨l, fun he => h₁ (mul_mem he (hle (hab hz))), fun x hx => ?_⟩
    have hmul (e e' v) : A (e * e') v = A e (A e' v) :=
      LinearMap.congr_fun (map_mul (S.action N).rep ⟨e, _⟩ ⟨e', _⟩) v
    rw [show A e (c x) = A (e * z) (c x) by
      rw [hmul, hA ⟨z, hle (hab hz)⟩, Layer.mk_eq_one_iff.2 hz, map_one, one_smul]]
    generalize e * z = e at hy hl
    have hdA {n} (hn : n ∈ N₁.subgroup) (v) : d n • v = A n v - v := by
      rw [hd ⟨n, hle hn⟩, hA ⟨n, hle hn⟩, sub_smul, one_smul]
    refine huniq (by simp [hx]) fun u hu => ?_
    obtain ⟨n, hn, hu⟩ := mem_above.1 hu
    have hn' := Subgroup.Normal.conj_mem' inferInstance n hn e
    have hu' : s.proj (y⁻¹ * u * y) = (e⁻¹ * n * e :) := by simp [hy, hu]
    have hW : y⁻¹ * u * y ∈ W := ⟨_, hn', hu'.symm⟩
    rw [show ⁅u, y * x * y⁻¹⁆ = y * ⁅y⁻¹ * u * y, x⁆ * y⁻¹ by group,
      hl _ (hq.proj_commutator hW (hker hx).1), hc x hx _ hW, hu', ← hu, hdA hn, hdA hn', map_sub,
      map_smul, ← hmul, ← hmul, smul_sub, mul_assoc, mul_inv_cancel_left]
  obtain ⟨hone, honto, -⟩ := coord_bijective h π hsurj φ (hφ.trans (by
      ext y
      refine ⟨fun ⟨e, he, hy⟩ => ⟨e, he, (hπ y e hy.symm).symm⟩, fun ⟨e, he, hy⟩ => ?_⟩
      obtain ⟨z, hz, hy⟩ := hlift (e := e) hy.symm
      exact ⟨e * z, mul_mem he (N₁.le_kernel (hab hz)), hy.symm⟩)) c cont mul
    (fun y u hy x hx => by
      obtain ⟨l, h₁, hl⟩ := conj y u hy
      rw [hl x hx, h₁ u.2, hA, Units.val_one, one_smul]) (LinearMap.range f.hom) (by
      rintro _ ⟨v, rfl⟩
      obtain ⟨x, hx, rfl⟩ := s.coord_surjective v
      refine ⟨x, hπ x 1 hx, huniq (hπ x 1 hx) fun u hu => ?_⟩
      have := hq.commutator_mul_right (y := 1) hu W.one_mem hx
      rwa [mul_one, commutatorElement_one_right, hq.map_one, zero_add] at this)
  exact ⟨⟨π, hsurj, hone, c, cont, mul, honto, fun y e => conj y e⟩, hπ⟩

end Lifts

end MainClauses.AnabelianReciprocity.Tower
