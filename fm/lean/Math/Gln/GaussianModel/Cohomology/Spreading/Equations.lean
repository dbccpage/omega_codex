import Gln.GaussianModel.Cohomology.Variety.Ruled
import Gln.GaussianModel.Cohomology.Variety.Immersion
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Defs
import Gln.GaussianModel.Cohomology.GenericFibre.FibreRing

noncomputable section

namespace GaussianCohomology.Spread

open Finset RamanujanBound Variety Function Filter

variable {k : Type} [Field k] {X Y X' Y' : Variety k}

theorem identifies_toCut (f : Map Y X) (I : Ideal X.A) [X.Homog I] (ker : ∀ a ∈ I, f.ring a = 0) (irr : X.irr.map f.ring ≤ Y.irr.radical)
    (ample : ∃ h, Y.Ample (f.deg h)) (inj : ∀ x ∈ X.zeros I, ∀ g, ∀ a ∈ X.deg g, f.ring a = 0 → ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val * a ∈ I)
    (surj : ∀ x ∈ X.zeros I, ∀ g, ∀ b ∈ Y.deg (f.deg g), ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ a ∈ X.deg (s.deg + g), f.ring a = f.ring s.val * b) :
    (f.toCut I ker).Identifies := by
  let j := f.toCut I ker
  let c := X.cutMap I
  let out (y : j.push (j.pull (X.cut I).O)) : Y.A := j.pullStructureSheafIso.hom (j.fromPush _ y)
  have unit (a) : out (j.unit (X.cut I).O a) = j.ring a := (congrArg j.pullStructureSheafIso.hom.hom (j.fromPush_pushLift ..)).trans (j.pullStructureSheafIso_toPull a)
  have mem (x) : c.pt x ∈ X.zeros I := (X.range_pt_cut I).le ⟨x, rfl⟩
  refine ⟨(Ideal.map_map c.ring j.ring).trans_le irr, ample, fun x hx => ⟨Mod.injOn_of_deg _ ?_ x hx, Mod.surjOn_of_deg _ ?_ x hx⟩⟩
  · rintro x - g _ ⟨a, ha, rfl⟩ e
    obtain ⟨s, n, m⟩ := inj _ (mem x) g a ha ((unit _).symm.trans ((congrArg out e).trans (by simp [out])))
    exact ⟨_, (c.mem_pt s.mem).not.1 n, Ideal.Quotient.eq_zero_iff_mem.2 m⟩
  · intro x _ g y hy
    obtain ⟨s, n, a, ha, e⟩ := surj _ (mem x) g (out y) (j.pullStructureSheafIso.hom.map_mem (j.fromPush_mem hy))
    refine ⟨_, (c.mem_pt s.mem).not.1 n, c.ring a, j.push_eq ((j.unit _).map_mem (c.map_mem ha)) (Mod.smul_mem _ (c.map_mem s.mem) hy) <|
      (Mod.equiv j.pullStructureSheafIso).injective ((unit _).trans (e.trans ?_))⟩
    rw [map_smulₛₗ, map_smul]
    rfl

structure Presents (f : Map Y X) (I : Ideal X.A) (u : X.Form) : Prop where
  ker : I ≤ RingHom.ker f.ring
  irr : X.irr.map f.ring ≤ Y.irr
  deg : Surjective f.deg
  one : f.ring u.val = 1
  notMem : ∀ x ∈ X.zeros I, u.val ∉ x.ideal
  inj (g : X.G) : ∃ r : Y.A →ₗ[k] X.A, ∀ a ∈ X.deg g, u.val * a - r (f.ring a) ∈ I
  surj (g : X.G) : ∀ᶠ n : ℕ in atTop, ∀ b ∈ Y.deg (f.deg g), ∃ a ∈ X.deg (n • u.deg + g), f.ring a = b

theorem presents_cut (I : Ideal X.A) [X.Homog I] : Presents (X.cutMap I) I 1 :=
  have ⟨r, e⟩ := (X.cutMap I).alg.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 Ideal.Quotient.mk_surjective)
  ⟨Ideal.mk_ker.ge, le_rfl, surjective_id, rfl, fun x _ => x.ideal.one_notMem,
    fun _ => ⟨r, fun a _ => by rw [Form.val_one, one_mul]; exact Ideal.Quotient.eq.1 congr($e ((X.cutMap I).ring a)).symm⟩,
    fun _ => .of_forall fun _ _ ⟨a, m, e⟩ => ⟨a, by simpa, e⟩⟩

variable (X) in
theorem presents_id : Presents (.id X) ⊥ 1 :=
  ⟨bot_le, (Ideal.map_id _).le, surjective_id, rfl, fun x _ => x.ideal.one_notMem, fun _ => ⟨.id, by simp⟩, by simp⟩

variable {f : Map Y X} {f' : Map Y' X'} {I : Ideal X.A} {I' : Ideal X'.A} {u : X.Form} {u' : X'.Form} [X.Homog I] [X'.Homog I']

theorem Presents.identifies [Y.Projective] (h : Presents f I u) : (f.toCut I h.ker).Identifies :=
  identifies_toCut f I _ (h.irr.trans Ideal.le_radical) (h.deg.exists.1 Y.exists_ample)
    (fun x m g a ha e => ⟨u, h.notMem x m, (h.inj g).elim fun r q => by simpa [e] using q a ha⟩)
    fun x m g b hb => (h.surj g).exists.elim fun n q => ⟨u ^ n, mt (x.isPrime.mem_of_pow_mem n) (h.notMem x m), by simpa [h.one] using q b hb⟩

theorem Presents.prod [f.Linear] [f'.Linear] (h : Presents f I u) (h' : Presents f' I' u') :
    Presents (f.prodMap f') (I.map (X.fst X').ring ⊔ I'.map (X.snd X').ring) ((X.fst X').form u * (X.snd X').form u') := by
  have l : (f.prodMap f').ring.comp (X.fst X').ring = (Y.fst Y').ring.comp f.ring := congr(($(Map.fst_pair (f.comp (Y.fst Y')) (f'.comp (Y.snd Y')))).ring)
  have r : (f.prodMap f').ring.comp (X.snd X').ring = (Y.snd Y').ring.comp f'.ring := congr(($(Map.snd_pair (f.comp (Y.fst Y')) (f'.comp (Y.snd Y')))).ring)
  have tmul (X X' : Variety k) (a b) : (a ⊗ₜ b : (X.prod X').A) = (X.fst X').ring a * (X.snd X').ring b :=
    ((Algebra.TensorProduct.tmul_mul_tmul (R := k) a 1 1 b).trans (by simp)).symm
  have app (a b) : (f.prodMap f').ring (a ⊗ₜ b) = f.ring a ⊗ₜ f'.ring b := (tmul Y Y' _ _).symm
  have deg (g : X.G × X'.G) : (f.prodMap f').deg g = (f.deg g.1, f'.deg g.2) := Prod.ext (add_zero _) (zero_add _)
  refine ⟨sup_le (Ideal.map_le_iff_le_comap.2 fun a m => congr($l a).trans ((congrArg _ (h.ker m)).trans (Y.fst Y').ring.map_zero))
    (Ideal.map_le_iff_le_comap.2 fun a m => congr($r a).trans ((congrArg _ (h'.ker m)).trans (Y.snd Y').ring.map_zero)), ?_,
    fun g => (h.deg.prodMap h'.deg g).imp fun g => (deg g).trans, ?_, fun x m => x.isPrime.mul_notMem ?_ ?_, fun g => ?_, fun g => ?_⟩
  · refine (Ideal.map_mul (f.prodMap f').ring (X.irr.map (X.fst X').ring) (X'.irr.map (X.snd X').ring)).trans_le ?_
    rw [Ideal.map_map, Ideal.map_map, l, r, ← Ideal.map_map, ← Ideal.map_map]
    exact Ideal.mul_mono (Ideal.map_mono h.irr) (Ideal.map_mono h'.irr)
  · exact (congrArg _ (tmul X X' u.val u'.val).symm).trans ((app ..).trans (by rw [h.one, h'.one]; rfl))
  · exact ((X.fst X').mem_pt u.mem).not.1 (h.notMem _ ((X.fst X').le_pt.2 (le_sup_left.trans m)))
  · exact ((X.snd X').mem_pt u'.mem).not.1 (h'.notMem _ ((X.snd X').le_pt.2 (le_sup_right.trans m)))
  · obtain ⟨ρ, p⟩ := h.inj g.1
    obtain ⟨ρ', q⟩ := h'.inj g.2
    let ψ : (Y.prod Y').A →ₗ[k] (X.prod X').A := TensorProduct.map ρ ρ'
    refine ⟨ψ, fun a ha => prod_induction ha (fun a ha b hb => ?_) fun (a b : (X.prod X').A) p q => ?_⟩
    · rw [show ψ ((f.prodMap f').ring (a ⊗ₜ b)) = _ from (congrArg ψ (app a b)).trans (tmul X X' (ρ (f.ring a)) (ρ' (f'.ring b))), tmul X X']
      convert add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ ((X.snd X').ring (u'.val * b)) (Ideal.mem_map_of_mem (X.fst X').ring (p a ha))))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ ((X.fst X').ring (ρ (f.ring a))) (Ideal.mem_map_of_mem (X.snd X').ring (q b hb)))) using 1
      simp only [map_sub, map_mul, Form.val_mul, Map.form_val]; ring
    · convert add_mem p q using 1
      change _ * (a + b) - ψ ((f.prodMap f').ring (a + b)) = _
      rw [map_add, map_add]; ring
  · filter_upwards [h.surj g.1, h'.surj g.2] with n p q b hb
    rw [deg g] at hb
    refine prod_induction (C := fun b => ∃ a ∈ _, (f.prodMap f').ring a = b) hb (fun a ha b hb => ?_) fun _ _ ⟨a, ha, p⟩ ⟨b, hb, q⟩ => ⟨a + b, add_mem ha hb, by rw [map_add, p, q]⟩
    obtain ⟨a, m, rfl⟩ := p a ha
    obtain ⟨b, m', rfl⟩ := q b hb
    exact ⟨a ⊗ₜ b, (X.prod X').O.mem_of_eq (g := (_, _)) (Submodule.apply_mem_map₂ _ m m')
      (Prod.ext (show _ = n • (u.deg + 0) + g.1 by simp) (show _ = n • (0 + u'.deg) + g.2 by simp)), app a b⟩

variable {K : Type} [Field K] [Algebra k K] {h : X.G} (D : (X.extend K).Double h)

def eqn : ((X.ruled h).extend K).A :=
  let u := ((X.ruled h).extendMap K).ring (Ruled.u X h).val
  let v := ((X.ruled h).extendMap K).ring (Ruled.v X h).val
  ((Ruled.proj X h).extend K).ring D.Q * (u * u) - v * (v - ((Ruled.proj X h).extend K).ring D.f * u)

theorem exists_presents : ∃ m : Map ((X.extend K).ruled h) ((X.ruled h).extend K), m.Linear ∧
    ((Ruled.proj X h).extend K).comp (m.comp D.toRuled) = D.proj ∧
    Presents (m.comp D.toRuled) (.span {eqn D}) (((X.ruled h).extendMap K).form (Ruled.u X h)) := by
  let e := (X.ruled h).extendMap K
  let p := (Ruled.proj X h).extend K
  let u := e.form (Ruled.u X h)
  let v := e.form (Ruled.v X h)
  obtain ⟨m, _, mp, mu, mv, md⟩ : ∃ m : Map ((X.extend K).ruled h) (X.ruled h), m.Linear ∧ (Ruled.proj X h).comp m = (X.extendMap K).comp (Ruled.proj _ _) ∧
      m.ring (Ruled.u X h).val = (Ruled.u _ _).val ∧ m.ring (Ruled.v X h).val = (Ruled.v _ _).val ∧ ∀ g : X.G × ℤ, m.deg g = g :=
    ⟨Ruled.lift (h := h) ((X.extendMap K).comp (Ruled.proj _ _)) _ _ _ (Ruled.u (X.extend K) h).mem (Ruled.v_mem (X.extend K) h)
      ((Ruled.irr_eq ..).trans_le (Ideal.mul_le_inf.trans (inf_le_right.trans Ideal.le_radical))),
      ⟨fun c => (Ruled.lift_proj ..).trans (congrArg (Ruled.proj (X.extend K) h).ring (Map.Linear.commutes (f := X.extendMap K) c))⟩,
      Ruled.proj_comp_lift .., Ruled.lift_u .., Ruled.lift_v .., fun g => show (g.1, 0) + g.2 • (0, 1) = g by simp⟩
  let q := m.toExtend.comp D.toRuled
  have hq (a) : q.ring (e.ring a) = D.toRuled.ring (m.ring a) := congrArg D.toRuled.ring (Map.toExtend_extendMap_ring a)
  have hu : q.ring u.val = 1 := (hq _).trans (mu ▸ Ruled.lift_u ..)
  have hv : q.ring v.val = D.w := (hq _).trans (mv ▸ Ruled.lift_v ..)
  have hp (a) : q.ring (p.ring a) = D.proj.ring a := extend_induction (fun c a => by
    simp only [map_mul, Map.Linear.commutes (f := p), Map.Linear.commutes (f := q), Map.Linear.commutes (f := D.proj)]
    exact congrArg (algebraMap K D.cover.A c * ·) ((hq _).trans (congr(D.toRuled.ring (($mp).ring a)).trans (Ruled.lift_proj ..))))
    (fun _ _ a b => by simp only [map_add, a, b]) a
  have eq : eqn D = p.ring D.Q * (u.val * u.val) - v.val * (v.val - p.ring D.f * u.val) := rfl
  have irr : ((X.ruled h).extend K).irr = (X.extend K).irr.map p.ring * .span {u.val, v.val} := by
    change (X.ruled h).irr.map e.ring = (X.irr.map (X.extendMap K).ring).map _ * _
    rw [Ruled.irr_eq, Ideal.map_mul, Ideal.map_span, Set.image_pair, Ideal.map_map, Ideal.map_map]
    rfl
  let r : D.cover.A →ₗ[K] ((X.ruled h).extend K).A :=
    LinearMap.mulRight K u.val ∘ₗ p.alg.toLinearMap ∘ₗ ⟨⟨(·.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩ +
      LinearMap.mulRight K v.val ∘ₗ p.alg.toLinearMap ∘ₗ ⟨⟨(·.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hr (a b) : r (D.proj.ring a + D.proj.ring b * D.w) = p.ring a * u.val + p.ring b * v.val := congrArg r (D.add_mul_w a b)
  have deg (g : X.G × ℤ) : q.deg g = g.1 := (congrArg D.toRuled.deg (md g)).trans (show g.1 + g.2 • 0 = g.1 by simp)
  refine ⟨m.toExtend, inferInstance, Map.ext (RingHom.ext hp) (AddMonoidHom.ext fun g => deg (g, 0)), show Presents q _ u from ?_⟩
  clear_value r q
  refine ⟨(Ideal.span_singleton_le_iff_mem _).2 ?_, ?_, fun g => ⟨_, deg (g, 0)⟩, hu, fun x m (z : u.val ∈ x.ideal) => x.relevant ?_, ?_, ?_⟩
  · simp [eq, hu, hv, hp, D.w_eq]
  · refine (Ideal.map_mono (irr.trans_le (Ideal.mul_le_inf.trans inf_le_left))).trans ?_
    rw [Ideal.map_map, show q.ring.comp p.ring = D.proj.ring from RingHom.ext hp]
    rfl
  · refine irr.trans_le (Ideal.mul_le_inf.trans (inf_le_right.trans (Ideal.span_le.2 (Set.pair_subset z (x.isPrime.mem_of_pow_mem 2 ?_)))))
    convert sub_mem (Ideal.mul_mem_left _ (p.ring D.Q * u.val + v.val * p.ring D.f) z) (m (Ideal.mem_span_singleton_self _)) using 1
    rw [eq]; ring
  · rintro ⟨g, n⟩
    have pow (a) (j : ℕ) : eqn D ∣ u.val * (p.ring a * v.val ^ j) - u.val ^ j * r (D.proj.ring a * D.w ^ j) := by
      induction j with
      | zero => simp [show r (D.proj.ring a) = u.val * p.ring a by simpa [mul_comm] using hr a 0]
      | succ j ih =>
        obtain ⟨b, c, z⟩ := D.exists_eq (D.proj.ring a * D.w ^ j)
        obtain ⟨s, ih⟩ := ih
        rw [show D.proj.ring a * D.w ^ (j + 1) = D.proj.ring (c * D.Q) + D.proj.ring (b + c * D.f) * D.w by
          simp only [map_mul, map_add, ← D.w_eq]; linear_combination -D.w * z]
        rw [← z, hr] at ih
        exact ⟨v.val * s - u.val ^ j * p.ring c, by rw [hr]; simp only [map_mul, map_add]; linear_combination v.val * ih + u.val ^ j * p.ring c * eq⟩
    refine ⟨LinearMap.mulLeft K (u.val ^ n.toNat) ∘ₗ r, fun a ha => ?_⟩
    let S := ((Ideal.span {eqn D}).restrictScalars K).comap (LinearMap.mulLeft K u.val - LinearMap.mulLeft K (u.val ^ n.toNat) ∘ₗ r ∘ₗ
      (⟨q.ring, fun c => (congrArg q.ring (p.alg.commutes c).symm).trans (hp _)⟩ : _ →ₐ[K] D.cover.A).toLinearMap)
    refine extend_deg_induction (C := (· ∈ S)) ha (fun c (a : MvPolynomial (Fin 2) X.A) ha => Algebra.smul_def c (e.ring a) ▸ S.smul_mem c ?_) fun _ _ => add_mem
    refine (congrArg e.ring a.as_sum).trans (map_sum e.ring ..) ▸ sum_mem fun d hd => ?_
    obtain rfl : n = (d 0 + d 1 : ℕ) := by_contra fun ne => MvPolynomial.mem_support_iff.1 hd <|
      (X.regrade_deg_eq_bot (.inl X.G ℤ) (l := (g, n) - Finsupp.weight ![(0, 1), (h, 1)] d) fun _ z => ne <| by
        have := congrArg Prod.snd z
        simp [Finsupp.weight_apply, Finsupp.sum_fintype] at this
        omega).le ((mem_poly _ _).1 ha d)
    rw [show e.ring (MvPolynomial.monomial d (a.coeff d)) = p.ring ((X.extendMap K).ring (a.coeff d)) * (u.val ^ d 0 * v.val ^ d 1) from
      (congrArg e.ring (show _ = (Ruled.proj X h).ring (a.coeff d) * ((Ruled.u X h).val ^ d 0 * (Ruled.v X h).val ^ d 1) by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_pow, Fin.prod_univ_two]; rfl)).trans (by simp only [map_mul, map_pow]; rfl)]
    generalize (X.extendMap K).ring (a.coeff d) = b
    refine Ideal.mem_span_singleton.2 (((pow b (d 1)).mul_left (u.val ^ d 0)).trans (dvd_of_eq ?_))
    change _ = u.val * _ - u.val ^ (d 0 + d 1) * r (q.ring _)
    simp only [map_mul, map_pow, hp, hu, hv, one_pow, one_mul]; ring
  · rintro ⟨g, n⟩
    filter_upwards [eventually_ge_atTop (1 - n).toNat] with j l b hb
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (j : ℤ) + n = i + 1 := ⟨(j + n - 1).toNat, by omega⟩
    replace hb : b ∈ D.cover.deg g := D.cover.O.mem_of_eq hb (deg (g, n))
    refine ⟨u.val ^ i * (p.ring b.1 * u.val + p.ring b.2 * v.val), Variety.mul_mem _ (Variety.pow_mem _ u.mem i) (h := ((g, 1) : X.G × ℤ))
      (add_mem (Variety.mul_mem _ (p.map_mem hb.1) u.mem ?_) (Variety.mul_mem _ (p.map_mem hb.2) v.mem ?_)) ?_, ?_⟩
    · exact show (g, 0) + (0, 1) = ((g, 1) : X.G × ℤ) by simp
    · exact show (g - h, 0) + (h, 1) = ((g, 1) : X.G × ℤ) by simp
    · exact Prod.ext (show i • (0 : X.G) + g = j • 0 + g by simp) (show i • (1 : ℤ) + 1 = j • 1 + n by simp [hi])
    · simpa [hp, hu, hv] using D.add_mul_w b.1 b.2

end GaussianCohomology.Spread
