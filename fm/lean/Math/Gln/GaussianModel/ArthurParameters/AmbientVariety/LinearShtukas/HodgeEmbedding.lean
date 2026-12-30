import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.HodgeSystems
import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.TangentSeparation

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ArthurParameters.Carrier.Inside

open Matrix Cartan Chevalley Word Ground
open scoped MatrixGroups DualNumber

variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  {w : List C.Node} {𝔖 : Setup G 𝔊 w} (A : Inside 𝔖) (b : n)

theorem prod_update {R τ : Type} [CommRing R] (f : n → τ → R) (i : n → τ) (t) : ∏ a, f a (Function.update i b t a) = (∏ a ∈ {b}ᶜ, f a (i a)) * f b t := by
  rw [Fintype.prod_eq_prod_compl_mul b, Function.update_self]; exact congrArg (· * _) (Finset.prod_congr rfl (by simp +contextual))

theorem chamber_mem_scheme (z : Path 𝔊.k 𝔖) (j) : z.ch j ∈ G.scheme _ := mul_mem (G.map_mem_scheme _ z.scheme) (mul_mem z.mem.1 (G.chain_mem _ w z.μ j))

theorem const_mem {δ} (m : δ ∈ 𝔖.Γ) : 𝔊.const 𝔊.k δ ∈ G.scheme _ := G.map_mem_scheme _ (G.points_le_scheme (𝔖.lattice.le m))

theorem offset_eq (z : Path 𝔊.k 𝔖) (j) : z.offset b j = (𝔊.const _ z.near.choose)⁻¹ * z.ch j * (𝔊.disc _).scale (G.depth b) := by
  rw [Shtuka.offset, Shtuka.rewind, ← eq_mul_inv_of_mul_eq z.frob]; rfl

theorem same_lattice {y z : Path 𝔊.k 𝔖} {j c} (h : ∀ i, (A.system j).val i y.family = c * (A.system j).val i z.family) : ∃ δ ∈ 𝔖.Γ,
    (𝔊.disc _).Within 0 (((𝔊.disc _).scale (G.depth b))⁻¹ * ((z.ch j)⁻¹ * 𝔊.const _ δ * y.ch j) * (𝔊.disc _).scale (G.depth b)) := by
  choose i ne using fun b => A.H.exists_ne (y.family.linear b j)
  have det (z : Path 𝔊.k 𝔖) := G.det_points z.near.choose_spec.1
  obtain ⟨U, a⟩ := A.H.separates (y.family.linear b j) (z.family.linear b j)
    ((∏ a ∈ {b}ᶜ, (A.H.f (i a)).val (y.family.linear a j))⁻¹ * (c * ∏ a ∈ {b}ᶜ, (A.H.f (i a)).val (z.family.linear a j))) rfl ((det y).trans (det z).symm) fun t => by
      rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ (Finset.prod_ne_zero_iff.2 fun a _ => ne a), mul_assoc]
      have (z : Path 𝔊.k 𝔖) := prod_update b (fun a i => (A.H.f i).val (z.family.linear a j)) i t
      exact (this y).symm.trans ((h _).trans (congrArg _ (this z)))
  obtain ⟨e, m, near, k⟩ := Linear.of_agree (le_of_add_le_right A.H.room) a
  obtain ⟨δ, m, e⟩ := A.near e m _ y.near.choose_spec.1 _ z.near.choose_spec.1 near
  obtain ⟨V, e⟩ := k δ e
  have p (z : Path 𝔊.k 𝔖) : (z.family.linear b j).G.map (algebraMap _ (𝔊.L 𝔊.k)) = _ := Disc.map_num (z.offset_within b j).1
  rw [Matrix.map_mul (M := V), p, p, smul_mul_assoc, mul_smul_comm, mul_smul_comm, ((Units.isUnit _).pow _).smul_left_cancel, ← Matrix.mul_assoc] at e
  replace e : ((𝔊.const _ z.near.choose * z.offset b j)⁻¹ * (𝔊.const _ (δ * y.near.choose) * y.offset b j)).1 = _ := (Units.inv_mul_eq_iff_eq_mul _).2 e
  obtain ⟨M, k⟩ := (𝔊.disc _).exists_integral (g := ((𝔊.disc _).scale (G.depth b))⁻¹ * ((z.ch j)⁻¹ * 𝔊.const _ δ * y.ch j) * (𝔊.disc _).scale (G.depth b))
    (fun a c => Set.mem_of_eq_of_mem (.trans (by simp only [offset_eq, map_mul]; group) congr($e a c)) ((𝔊.disc _).map_mem _))
    ((det_units_conj' ..).trans (G.det_eq_one (mul_mem (mul_mem (inv_mem (chamber_mem_scheme z _)) (const_mem m)) (chamber_mem_scheme y _))))
  exact ⟨δ, m, k ▸ Disc.within_integral M⟩

theorem separates (z y : Path 𝔊.k 𝔖) (h : ∀ j, ∃ c, ∀ i, (A.system j).val i y.family = c * (A.system j).val i z.family) [Nonempty n] : ∃ δ ∈ 𝔖.Γ, z.Moves δ y := by
  choose δ m p using fun b j => A.same_lattice b (h j).choose_spec
  have q (b : n) (j : Fin (w.length + 1)) : (𝔊.disc 𝔊.k).Within (𝔖.reach + 0 + 𝔖.reach) (𝔊.const _ (z.near.choose⁻¹ * δ b j * y.near.choose)) := by
    convert ((z.offset_within b j).mul (p b j)).mul (y.offset_within b j).inv using 1
    simp only [offset_eq, map_mul, map_inv]; group
  obtain ⟨a⟩ := ‹Nonempty n›
  refine ⟨_, inv_mem (m a 0), fun j l => G.mem_I_of_keeps _ (mul_mem (inv_mem (mul_mem (const_mem (inv_mem (m a 0))) (chamber_mem_scheme z _))) (chamber_mem_scheme y _)) fun b => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ i : Fin (w.length + 1), i = j := ⟨⟨j, by omega⟩, rfl⟩
  rw [inv_mul_eq_one.1 (𝔖.deep _ (mul_mem (inv_mem (m a 0)) (m b j)) _ y.near.choose_spec.1 ?_), ← Disc.bounded_conj]
  · simpa using (p b j).1
  · refine (congrArg _ ?_).mp (((q a 0).inv.mul (q b j)).mono (by unfold Setup.reach; omega))
    simp only [map_mul, map_inv]; group

theorem eq_zero_of_entries {R : Type} [CommRing R] (s : C.Node) {c : R} (h : ∀ a b, rise G b s a < rise G b s b → G.x (-s.aff.root) c a b = 0) : c = 0 := by
  classical
  have m := (G.x_mem_group (α := -s.aff.root) (c := c) (F := .only (fun μ => ∃ i : ℤ, i < 0 ∧ μ = i • s.aff.root.wt)
    (by rintro _ _ ⟨i, p, rfl⟩ ⟨j, q, rfl⟩; exact ⟨i + j, by omega, (add_smul ..).symm⟩))).2
      fun n => (n ⟨-1, by simp⟩).elim
  suffices G.x (-s.aff.root) c = G.x (-s.aff.root) 0 by simpa only [coord_x] using congr(G.coord (-s.aff.root) ($this).1)
  rw [x_zero]; ext a b
  by_contra ne
  obtain ⟨i, neg, e⟩ : ∃ i : ℤ, i < 0 ∧ G.wt a - G.wt b = i • s.aff.root.wt := by have := m.2 a b; simp only [Gauge.mem_only, Matrix.sub_apply, sub_eq_zero, ne_eq] at this; tauto
  have sign : s.aff.level = 0 ∧ 0 < s.aff.root.wt ⬝ᵥ C.reg ∨ s.aff.level = 1 := by obtain i | _ := s; exacts [.inl ⟨rfl, C.A_reg_pos i⟩, .inr rfl]
  have lt : rise G b s a < rise G b s b := by
    zify; rw [coe_rise, coe_rise, G.wall_add b s (eq_add_of_sub_eq' e), depth, depth, e, sub_self, zero_dotProduct, smul_dotProduct, smul_eq_mul]
    obtain ⟨l, p⟩ | l := sign <;> rw [l]
    exacts [by have := mul_neg_of_neg_of_pos neg p; omega, by omega]
  exact ne ((h a b lt).trans (one_apply_ne (by rintro rfl; omega)).symm)

theorem exists_factor (z : Path 𝔊.k 𝔖) (β : MvPowerSeries (Fin w.length) 𝔊.k →ₐ[𝔊.k] 𝔊.k[ε]) (j : Fin w.length) (nil : ∀ i, β (.X i) ^ 𝔊.q = 0)
    (zero : ∀ i < j, β (.X i) = 0) : ∃ M : Matrix n n (𝔊.Δ 𝔊.k), (z.deform.linear b j.succ).B.map (Δ.map β) =
      𝔊.diag _ (rise G b w[j]) * (G.x (-w[j].aff.root) (-Δ.teich 𝔊 (β (.X j)))).1 * M.map (Δ.map (Algebra.ofId 𝔊.k 𝔊.k[ε])) := by
  obtain ⟨M, e, -⟩ := (spells_turn (G.scale_wall_conj_affineRootSL2 (𝔊.disc _) b w[j] (z.μ j)⁻¹).symm).comp <| (spells_power (coe_fall G b w[j])).comp <|
    (spells_walk G w b z.μ j.1.zero_le j.2.le).comp <| (spells_power (d := G.depth b) (e := fun _ => pad G w) (l := pad G w) (by simp)).comp <|
    (spells_turn ((G.keeps_depth _ b).map_act (inv_mem z.mem))).comp (spells_walk G w b (z.μ.map Δ.σ) j.succ.is_le le_rfl)
  refine ⟨M, toW_injective ?_⟩
  have μ (i : Fin w.length) : z.deform.μ.map (Δ.map β) i = (z.μ i).map (Δ.map (Algebra.ofId 𝔊.k 𝔊.k[ε])) * SL2.lower (Δ.teich 𝔊 (β (.X i))) := by
    refine (map_mul ..).trans (congrArg₂ _ ?_ ?_) <;> ext a c : 1
    exacts [by simp [Algebra.ext_id _ (β.comp _) (Algebra.ofId ..)], by fin_cases a <;> fin_cases c <;> simp [SL2.lower, Path.coordinate]]
  have one : SL2.lower (0 : 𝔊.Δ 𝔊.k[ε]) = 1 := Subtype.ext one_fin_two.symm
  have p := congr($(map_walk G w b (.of (Algebra.ofId 𝔊.k 𝔊.k[ε])) z.μ (j := 0) (l := j) (ν := z.deform.μ.map (Δ.map β)) fun i l lt => by
    rw [μ ⟨i, l⟩, zero _ lt, map_zero, one, mul_one]; rfl).b)
  have q := congr($(map_walk G w b (.of (Algebra.ofId 𝔊.k 𝔊.k[ε])) (z.μ.map Δ.σ) (j := j + 1) (l := w.length) (ν := (z.deform.μ.map (Δ.map β)).map Δ.σ) fun i l _ => by
    rw [Gal.map.eq_1 _ (Gal.map _ _), μ ⟨i, l⟩]; ext a c : 1; fin_cases c <;> simp [SL2.lower, mul_apply, nil, Δ.map_σ]).b)
  have r : ((𝔊.disc _).act (G.depth b) (𝔊.incl z.deform.h)⁻¹).map (Δ.map β) = ((𝔊.disc _).act (G.depth b) (𝔊.incl z.h)⁻¹).map (Δ.map (Algebra.ofId 𝔊.k 𝔊.k[ε])) := by
    rw [show 𝔊.incl z.deform.h = _ from incl_map .., ← map_inv, Ground.map, ← (hom _).act b (inv_mem z.mem)]
    ext; simp [Algebra.ext_id _ (β.comp _) (Algebra.ofId ..)]
  rw [map_mul, map_mul, ← Hom.disc_of, ← Hom.disc_of, ← map_toW, ← map_toW, ← e, ← Linear.eq]
  refine congr($(map_circuit G w b (.of β) (j + 1) _ (ν := z.deform.μ.map (Δ.map β)) fun _ _ => rfl).b).trans ?_
  rw [circuit, walk_succ G w b _ j.1.zero_le j.2, Hom.disc_of, r, μ, _root_.mul_inv_rev, galleryStepIncrement, map_mul (G.sl _), map_inv (G.sl _) (SL2.lower _),
    sl_lower, ← x_neg, ← map_inv _ (z.μ j), ← map_sl]
  simp only [Ambient.Inclusion.comp_b, ← p, ← q, Matrix.map_mul, mul_assoc]
  simp [-coe_units_inv, -map_inv, map_toW, mul_assoc, Ground.diag]; rfl

open TrivSqZeroExt in
theorem immersion (z : Path 𝔊.k 𝔖) (v : Fin w.length → 𝔊.k) {β : MvPowerSeries (Fin w.length) 𝔊.k →ₐ[𝔊.k] 𝔊.k[ε]}
    (jet : ∀ f, (β f).fst = f.constantCoeff ∧ (β f).snd = ∑ j, v j * f.coeff (.single j 1))
    (h : ∀ s, ∃ c, ∀ i, ∑ j, v j * ((A.system s).val i z.deform).coeff (.single j 1) = c * (A.system s).val i z.family) : v = 0 := by
  have X (i : Fin w.length) : β (.X i) = inr (v i) := by ext <;> simp [jet, MvPowerSeries.coeff_X, Finsupp.single_left_inj]
  have l : z.deform.J ≤ (Ideal.span {ε}).comap (Hom.of β).toRingHom := fun f m => Ideal.mem_span_singleton.2 (DualNumber.fst_eq_zero_iff_eps_dvd.1 ((jet f).1.trans m))
  have room := A.H.room
  ext j
  induction j using WellFoundedLT.induction with | _ j ih
  suffices -β (.X j) = 0 by simpa [X] using congr(($this).snd)
  refine eq_zero_of_entries (G := G) w[j] fun a b lt => ?_
  obtain ⟨M, e⟩ := exists_factor b z β j (fun i => pow_eq_zero_of_le 𝔊.F₀.one_lt_q (by rw [X, pow_two, inr_mul_inr])) fun i l => by simp [X, ih i l]
  obtain ⟨c, h⟩ := h j.succ
  let x (b : n) := (z.deform.linear b j.succ).map (.of β) l
  choose i ne using fun b => A.H.exists_ne ((x b).map (.of (fstHom 𝔊.k 𝔊.k 𝔊.k)) (by simp))
  simp only [Linear.Section.map _ (fstHom 𝔊.k 𝔊.k 𝔊.k)] at ne
  have := Linear.of_kernel (fun a => by have := rise_add_fall G b w[j] a; unfold breadth at room; nlinarith [j.pos])
    ((x b).dvd.trans ⟨𝔊.diag _ fun _ => 𝔊.r - 2 * breadth G w, by rw [diag_mul, Nat.add_sub_cancel' (by omega)]⟩) e
    (congr($(G.map_x ..).1).trans (by simp [X])) (A.H.immersion (x b) _ fun t => Linear.snd_eq (c := c) (a := ∏ a ∈ {b}ᶜ, (A.H.f (i a)).val (x a))
      ((map_prod (fstHom 𝔊.k 𝔊.k 𝔊.k) ..).trans_ne (Finset.prod_ne_zero_iff.2 fun a _ => ne a)) ?_) lt
  · simpa using congr($(G.map_x (f := Δ.res) ..) a b).symm.trans this
  rw [← prod_update b fun a i => (A.H.f i).val (x a)]
  simp only [x, Linear.Section.map, ← map_prod, jet]
  have o : origin.comp (IsScalarTower.toAlgHom 𝔊.k 𝔊.k (MvPowerSeries (Fin w.length) 𝔊.k)) = .id _ _ := Subsingleton.elim ..
  refine (h _).trans (congrArg _ (((A.system j.succ).isSection (Function.update i b t)).congr (origin (σ := Fin w.length) (A := 𝔊.k)) (.id 𝔊.k 𝔊.k)
    (x := z.deform) (y := z.family) (N := ⊥) .zero Ideal.isRadical_bot le_rfl le_rfl
    (by ext; simp [Path.deform, o]) (fun _ _ => by ext a c; fin_cases c <;> simp [Path.deform, o, mul_apply, SL2.lower]) 
    (by simp [Path.deform, AlgHom.comp_assoc, o])).symm)

end ArthurParameters.Carrier.Inside
