import Gln.GaussianModel.Arakelov.Eigenspaces.DiagonalBlocks
import Gln.GaussianModel.Arakelov.Transfer.Main
import Gln.GaussianModel.Arakelov.Digits.SquareOfVariety

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Matrix Filter Topology GaussianVarieties Finset
open Arakelov.Transfer hiding value
open Arakelov.Eigen (basis basis_mul)
open GaussianVarieties.Transfer (cube)
open Fintype (card)
variable {σ ν Λ : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype Λ] [DecidableEq Λ] {S : Blocks} {X : RamanujanBound.Variety Qbar} [e : Embedded X S] {U : Ruler} {d : ℕ}

abbrev ruler (β : ℕ+) : Ruler := ⟨atTop, (β * ·), tendsto_id.const_mul_atTop' β.pos, False⟩

theorem rational_unit {Y : ∀ u, Submodule Qbar ((Unit × ν) × (σ → Fin (U.w u)) → Qbar)} (h : (rational Qbar σ _ U).Mem Y) :
    (rational Qbar σ ν U).Mem fun u => (Y u).map (.funLeft _ _ (Prod.map ((), ·) id)) := mem_rational.2 fun ε p => by
  let f (w) := LinearEquiv.funCongrLeft Qbar Qbar ((Equiv.punitProd ν).symm.prodCongr (.refl (Spare ⊕ σ → Fin w)))
  have k (w s x) : f w (x ᵥ* letter w s) = f w x ᵥ* letter w (submatrix s ((), ·) ((), ·)) := by ext; simp [f, vecMul, dotProduct, Fintype.sum_prod_type, letter]
  have term (t) (h : Allowed U.free t) : ∃ s, Allowed U.free s ∧ ∀ w, Transfer.value s w = (Transfer.value t w).map (f w).toLinearMap := by
    induction t with
    | top => exact ⟨.top, trivial, fun w => ((Submodule.map_top _).trans (f w).range).symm⟩
    | bot => exact ⟨.bot, trivial, fun _ => (Submodule.map_bot _).symm⟩
    | ker s => exact ⟨.ker (submatrix s ((), ·) ((), ·)), fun _ _ => h _ _, fun w => Submodule.ext ((f w).surjective.forall.2 (by simp [Transfer.value, GaussianVarieties.Transfer.Term.eval, ← k]))⟩
    | range s => exact ⟨.range (submatrix s ((), ·) ((), ·)), fun _ _ => h _ _, fun w => Submodule.ext fun _ => (f w).surjective.exists.trans (by simp [Transfer.value, GaussianVarieties.Transfer.Term.eval, ← k, (f w).eq_symm_apply])⟩
    | sup _ _ a b => obtain ⟨⟨s, a, x⟩, t, b, y⟩ := h.imp a b; exact ⟨.sup s t, ⟨a, b⟩, fun w => .trans congr($(x w) ⊔ $(y w)) (Submodule.map_sup ..).symm⟩
    | inf _ _ a b => obtain ⟨⟨s, a, x⟩, t, b, y⟩ := h.imp a b; exact ⟨.inf s t, ⟨a, b⟩, fun w => .trans congr($(x w) ⊓ $(y w)) (Submodule.map_inf _ (f w).injective).symm⟩
  obtain ⟨t, a, near⟩ := mem_rational.1 h ε p
  refine (term t a).imp fun s => .imp_right fun e => near.mono fun u l => ?_
  beta_reduce; rw [e, show widen ((Y u).map (.funLeft _ _ (Prod.map ((), ·) id))) = (widen (Y u)).map (f (U.w u)).toLinearMap from Submodule.ext fun _ => by
    rw [Submodule.mem_map_equiv]; exact forall₂_congr fun _ _ => Submodule.mem_map_equiv (e := .funCongrLeft _ _ ((Equiv.punitProd ν).symm.prodCongr (.refl _))) (Y u)]
  have same (Y) : dim (Submodule.map (f (U.w u)).toLinearMap Y) = dim Y := congrArg _ ((f _).finrank_map_eq Y)
  rw [gap, ← Submodule.map_sup, same, same, same]; exact l.trans (by simp [dim])

variable (X) in
abbrev deg (n : ℕ) := e.unit fun _ => n

theorem smul_deg (k n : ℕ) : k • deg X n = deg X (k * n) := (map_nsmul ..).symm.trans (congrArg e.degree (by ext; simp))

theorem short_deg {I : Type} {u n : I → ℕ} (h : Short u n) : Digit.ShortDeg u (deg X <| n ·) := by
  convert Digit.ShortDeg.smul h (deg X 1); exact .trans (congrArg e.degree (by ext; simp)) (map_nsmul ..)

variable (σ X) in
structure Chart where
  {ν : Type}
  [fintype : Fintype ν] [dec : DecidableEq ν] [nonempty : Nonempty ν]
  𝔣 : Fibre Qbar σ ν
  hom : X.A →ₐ[Qbar] Germ Qbar σ ν
  regular (f) : hom f ∈ 𝔣.regular
  one (n) : hom (Jets.mon e 0 n) = 1
  inj {g f} : f ∈ X.deg g → hom f = 0 → f = 0
  (t c : Germ Qbar σ ν)
  unit : IsUnit t ∧ IsUnit c
  le : ∃ C, ∀ n, ∀ f ∈ X.deg (deg X n), t * hom f ∈ 𝔣.cell fun _ => C * (n + 1)
  ge : ∃ (C : ℕ) (F : ℕ × Fin (card ν) × (σ →₀ ℕ) → X.A), Digits (fun x => x.1 + x.2.2.degree) F ∧
    ∀ n j m, C * (m.degree + 1) ≤ n → F (n, j, m) ∈ X.deg (deg X n) ∧ hom (F (n, j, m)) = c * 𝔣.frame (Pi.single j (.monomial m 1))

attribute [instance] Chart.fintype Chart.dec Chart.nonempty

def Chart.Sees (C : Chart σ X) (m : S.Mark) : Prop := ∀ a > (0 : ℚ), ∀ᶠ β in atTop, ∀ Q : ℕ, ∀ t ∈ C.𝔣.regular, IsUnit t → ∀ z ∈ C.𝔣.regular, IsUnit z →
  (rational Qbar σ C.ν (ruler β)).Mem fun n => (X.deg (deg X ⌈(n : ℕ) * a⌉₊) ⊓ mark X m n).map (jet _ ∘ₗ .mulLeft _ (z ^ ((ruler β).w n / Q) * t) ∘ₗ C.hom.toLinearMap)

set_option maxHeartbeats 1200000 in
theorem exists_chart [Nontrivial X.A] {τ 𝔽 F R} [Ring 𝔽] [Norm 𝔽] [GaussianCohomology.Neumann 𝔽] [GaussianFoundations.Laurent.OpField F] [GaussianFoundations.Laurent.OpField R] [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R}
    (ρ : Realisation τ γ 𝔽) (moving : ∀ k, S.moving k) (size : card σ = S.dim) (B : Digit.Frame X (card σ)) (basis : B.IsBasis) (M : Finset S.Mark) : ∃ C : Chart σ X, ∀ m ∈ M, C.Sees m := by
  classical
  choose G high using fun (m : S.Mark) k => exists_powers (m k) (S.moving k)
  have legs (t : ℝ) : S.vol (S.units t) = t ^ card σ := by simp [Blocks.vol, Blocks.units, moving, size, Blocks.dim, prod_pow_eq_pow_sum]
  obtain ⟨E, simple⟩ := exists_expansion (σ := σ) (S := S) (size.trans (sum_subtype _ (by simpa) _)) 0 fun k => M.biUnion (G · k)
  obtain ⟨⟨a, x⟩⟩ : Nonempty (E.Φ × E.ν) := not_isEmpty_iff.1 fun _ => E.inj.elim fun _ h =>
    one_ne_zero ((map_one e.reduce).symm.trans (e.reduce_eq_zero.2 (h 0 0 _ (by simp) le_rfl 1 (MvPolynomial.isWeightedHomogeneous_one ..) (Subsingleton.elim ..))))
  have := Nonempty.intro x
  let r : Germ Qbar σ (E.Φ × E.ν) →ₐ[Qbar] Germ Qbar σ E.ν := MvPowerSeries.mapAlgHom (.pi fun v => Pi.evalAlgHom _ _ (a, v))
  have back (z) : r (copy z) = z := rfl
  have one {k z} (h : z ∈ E.fibre.simple E.Φ (S.moving k)) : ∃ e, IsIdempotentElem e ∧ ∃ u ∈ E.fibre.regular, IsUnit u ∧ z = copy (.C e * u) := by
    refine Submonoid.closure_induction (fun _ => (ite_eq_left (moving k)).mp) ⟨1, .one, 1, by simp⟩ ?_ h
    rintro _ _ - - ⟨_, i, _, m, u, rfl⟩ ⟨_, j, _, n, w, rfl⟩; exact ⟨_, i.mul j, _, mul_mem m n, u.mul w, by simp only [map_mul]; ring⟩
  have single {k z} (h : z ∈ E.fibre.simple E.Φ (S.moving k)) : copy (r z) ∈ E.fibre.simple Unit (S.moving k) := by
    obtain ⟨e, i, u, m, unit, rfl⟩ := one h; exact Submonoid.subset_closure ((ite_eq_left (moving k)).mpr ⟨e, i, u, m, unit, rfl⟩)
  have all (f) : ∃ y ∈ E.fibre.regular, copy y = E.map f := MvPolynomial.induction_on (motive := (E.map · ∈ E.fibre.regular.map copy)) f
      (fun c => Set.mem_of_eq_of_mem (E.map.commutes c) (Subalgebra.algebraMap_mem _ c)) (fun _ _ a b => map_add E.map .. ▸ add_mem a b) fun f v h => by
    obtain ⟨s, z, -, inv⟩ := E.coord v
    obtain ⟨e, i, u, m, -, k⟩ := one s
    obtain rfl := (IsIdempotentElem.iff_eq_one_of_isUnit (.of_mul_eq_one (u * r z).constantCoeff (by simpa [k, back, mul_assoc] using congr((r $inv).constantCoeff)))).1 i
    exact map_mul E.map .. ▸ mul_mem h ⟨u, m, by simp [k]⟩
  have jets {w f} (z : jet w (copy (Φ := Unit) (r (E.map f))) = 0) : jet w (E.map f) = 0 := by
    obtain ⟨y, -, k⟩ := all f; rw [← k] at z ⊢; exact funext fun p => congrFun z (((), p.1.2), p.2)
  let D : Expansion σ S 0 :=
    { fibre := E.fibre, map := (copy (Φ := Unit)).comp (r.comp E.map), c := E.c, c_mem := E.c_mem, kills _ m := by simp [RingHom.mem_ker.1 (E.kills m)], one k m := by simp [E.one k m]
      inj := E.inj.imp fun _ h g n w a b f m z => h g n w a b f m (jets z)
      coord v := have ⟨s, z, t, inv⟩ := E.coord v; ⟨single s, _, single t, by simpa using congrArg (copy <| r ·) inv⟩
      le := have ⟨t, u, C, h⟩ := E.le; ⟨_, (u.map r).map copy, C, fun g n l f m => (h g n l f m).imp fun _ => .imp_right fun k => by simpa [back] using congrArg (copy <| r ·) k⟩
      ge := have ⟨C, F, d, h⟩ := E.ge; ⟨C, F, d, fun g j m l => (h g j m l).imp_right (congrArg (copy <| r ·))⟩ }
  let φ := r.comp (E.hom (X := X))
  have reg (f) : φ f ∈ E.fibre.regular := by obtain ⟨f, rfl⟩ := e.surjective f; obtain ⟨y, m, k⟩ := all f; simpa [φ, ← k]
  have hom (f) : D.hom f = copy (φ f) := by obtain ⟨f, rfl⟩ := e.surjective f; rw [D.hom_reduce]; simp [φ, D]
  obtain ⟨⟨t, unit, C, le⟩, K, inj⟩ := And.intro E.le D.inj
  have inj {g n w f} (m : f ∈ X.deg (e.degree g)) (l : ∀ k, g k ≤ (n : ℕ)) (big : K * (n + 1) ≤ w) (z : jet w (D.hom f) = 0) : f = 0 := by
    obtain ⟨f, i, rfl⟩ := (e.deg_eq _).le m; exact e.reduce_eq_zero.2 (inj g n w (by simpa [moving]) big f i (by simpa using z))
  obtain ⟨z, -, eq⟩ := le 0 0 (by simp) 1 (MvPolynomial.isWeightedHomogeneous_one ..)
  replace eq : E.c * z = r t := by simpa [back] using congrArg r eq
  refine ⟨⟨E.fibre, φ, reg, fun n => by simp [φ, E.hom_mon, E.one _ (moving _)], fun {g f} m k => by
    obtain ⟨g, rfl⟩ := e.degree.surjective g
    exact inj (n := univ.sup (g · |>.toNat)) m (fun k => Int.toNat_le.1 (le_sup (f := (g · |>.toNat)) (mem_univ k))) le_rfl (by simp [hom, k]), z, E.c, ⟨isUnit_of_mul_isUnit_right (eq ▸ unit.map r), E.c_mem.2⟩,
    ⟨C, fun n f m => ?_⟩, ?_⟩, fun m mem a pos => ?_⟩
  · obtain ⟨f, i, rfl⟩ := (e.deg_eq _).le m
    obtain ⟨y, m, k⟩ := le _ n (by simp [moving]) f i
    exact Set.mem_of_eq_of_mem (E.c_mem.2.mul_left_cancel (by simpa [back, φ, ← mul_assoc, eq] using congrArg r k.symm)) m
  · obtain ⟨C, F, d, h⟩ := E.ge
    refine ⟨C, fun x => e.reduce (F (fun _ => x.1, x.2)), ((d.map e.reduce).comp fun x : ℕ × _ => (fun _ => x.1, x.2)).unit ⟨card S.ι + 1, fun _ => by simp; nlinarith⟩, fun n j m l => ?_⟩
    exact (h (fun _ => n) j m (by simp [moving, l])).imp (fun m => (e.deg_eq _).ge ⟨_, m, rfl⟩) fun k => by simpa [φ] using! congrArg r k
  obtain ⟨H, high⟩ := (eventually_all.2 (high m)).exists
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually_ge_atTop (K * (H + ⌈a⌉₊ + 1))] with β big Q t reg_t unit_t z reg_z unit_z
  have : (ruler β).Allows S := ⟨by simp [moving]⟩
  let ι : Link τ (ruler β) β := ⟨τ.N, τ.tendsto_N, fun _ => rfl⟩
  have lim : Tendsto (fun n : ℕ => (⌈n * a⌉₊ / n : ℝ)) atTop (𝓝 a) :=
    ((Rat.continuous_coe_real.tendsto _).comp ((tendsto_nat_ceil_mul_div_atTop pos.le).comp tendsto_natCast_atTop_atTop)).congr (by simp [mul_comm])
  have c : (ruler β).Close β id (fun n : ℕ => deg X ⌈n * a⌉₊) (fun (n : ℕ) _ => ⌈n * a⌉₊) fun _ => a := ⟨fun _ => rfl, .of_forall fun _ => rfl, fun _ => mod_cast pos, fun _ => by simpa [moving]⟩
  have c' : (ruler β).Close β id (fun n : ℕ => e.unit _) (fun n : ℕ => H • S.units n + fun _ => ⌈n * a⌉₊) fun _ => H + a := ⟨fun _ => rfl, .of_forall fun _ => rfl, fun _ => by positivity, fun k =>
    (ite_eq_left (moving k)).mpr ((lim.const_add _).congr' ((eventually_ne_atTop 0).mono fun _ n => by simp [Blocks.units, moving, add_div, n]))⟩
  have place {g h a} (c : (ruler β).Close (X := X) β id g h a) : Place σ fun i => B.V (g (ι i)) :=
    (Fits.nonempty (c.short ι |>.elim fun _ ⟨s, eq⟩ => (B.card_le s).elim fun C l => ⟨C * 2 ^ card σ, eq.mono fun i eq => by
      grw [eq, l, mul_assoc, ← mul_pow, two_mul, show 1 ≤ τ.N i from τ.N_pos i]⟩)).some
  obtain ⟨l⟩ : Nonempty (Spare ⊕ σ ↪ GaussianFoundations.Site) := inferInstance
  have pow {g n s} (m : g ∈ E.fibre.regular) (u : IsUnit g) (r : (ruler β).Rate n s) : (copy <| g ^ n ·) ∈ E.fibre.powers (ruler β) Unit :=
    ⟨1, 1, Unit, inferInstance, fun _ => g, fun _ => n, ⟨.one, .inr rfl⟩, fun _ => ⟨m, u, s, ge_of_tendsto' r fun _ => by positivity, r⟩, by simp [← Pi.one_def]⟩
  have hz := mul_mem (pow reg_z unit_z (n := ((ruler β).w · / Q)) (((tendsto_nat_floor_mul_div_atTop (a := (1 / Q : ℝ)) (by positivity)).comp (ruler β).big).congr fun _ => by
    simp only [Function.comp, one_div_mul_eq_div, Nat.floor_div_eq_div])) (pow reg_t unit_t (n := fun _ => 1) (s := 0) ((ruler β).big.const_div_atTop _))
  choose y inv using fun j => (show IsUnit (φ (Jets.mon e (S.axis j) fun _ => H)) from .map r <| (E.hom_mon ..).substr <|
    IsUnit.prod_univ_iff.2 fun k => (E.coord ⟨k, _⟩).2.elim fun _ h => .pow _ (.of_mul_eq_one _ h.2)).exists_right_inv
  have hy (j) := mul_mem hz (pow (E.fibre.inv_mem (reg _) (inv j)) (.of_mul_eq_one_right _ (inv j)) (c.of_tendsto (n := id) (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun _ n => (div_self (by simpa)).symm))))
  have pair (j) := (D.pair_mark ι ρ l B legs (hy j) c c' high (fun k f i => single (simple k f (mem_biUnion.2 ⟨m, mem, i⟩))) (place c) (place c') le_rfl)
  have good : ∀ᶠ n : ℕ in atTop, ∀ s, IsUnit s → ∀ f ∈ X.deg (e.unit (H • S.units n + fun _ => ⌈n * a⌉₊)), D.ex s (β * n) f = 0 → f = 0 := (eventually_ge_atTop 1).mono fun n p s u f m z =>
    inj (n := H * n + n * ⌈a⌉₊) m (fun _ => Int.ofNat_le.2 (add_le_add (by simp [Blocks.units, moving]) (Nat.ceil_le.2 (by grw [Nat.cast_mul, ← Nat.le_ceil])))) (by grw [← big]; nlinarith)
      (jet_eq_zero.2 ((Ideal.unit_mul_mem_iff_mem _ u).1 (jet_eq_zero.1 z)))
  have units (j) (n : ℕ) : IsUnit (copy (Φ := Unit) (z ^ (β * n / Q)) * copy (t ^ 1) * copy (y j ^ n)) := (((unit_z.pow _).map _).mul ((unit_t.pow _).map _)).mul (((IsUnit.of_mul_eq_one_right _ (inv j)).pow _).map _)
  have shift (j n s f) : D.ex (s * copy (y j ^ n)) (β * n) (f * Jets.mon e (S.axis j) (H • S.units n)) = D.ex s _ f := by
    rw [D.ex_mul, show Jets.mon e _ _ = (Jets.mon e (S.axis j) fun _ => H) ^ n by simp [Jets.mon, Blocks.units, moving, pow_mul, prod_pow], hom, mul_assoc, ← map_mul, map_pow φ, ← mul_pow, mul_comm (y j), inv, one_pow, map_one, mul_one]
  refine (rational_unit (U := ruler β) (Y := fun n : ℕ => (X.deg (deg X ⌈n * a⌉₊) ⊓ mark X m n).map (D.ex (copy (z ^ (β * n / Q)) * copy (t ^ 1)) _)) <| ((D.pair_sections ι ρ l B legs hz c (place c)).inf (.iInf fun j => pair j ?_)).congr
    (good.mono fun n h => le_antisymm ?_ ?_) |>.mem).of_eq fun n => (Submodule.map_comp ..).symm.trans (congrArg (Submodule.map · _) (LinearMap.ext fun f => funext fun p =>
      congr(jet _ $(show copy (z ^ (β * n / Q)) * copy (t ^ 1) * D.hom f = copy (z ^ (β * n / Q) * t * φ f) by rw [hom, pow_one, map_mul, map_mul]) (((), p.1), p.2))))
  · have s : Short τ.N fun i => ⌈τ.N i * a⌉₊ := (Short.times ⌈a⌉₊).mono fun _ => Nat.ceil_le.2 (by grw [Nat.cast_mul, ← Nat.le_ceil, mul_comm])
    refine le_of_forall_gt_imp_ge_of_dense fun r lt => (isMark_spanned ρ _ _ _ m (short_deg s) (by simpa [Blocks.units, moving, Pi.add_def] using! short_deg (X := X) ((Short.times H).add s))).realDimLeOfFinrankLe ?_
    filter_upwards [(tendsto_share (ι.place σ _) _).eventually_le_const lt, τ.tendsto_N.eventually good] with i l h
    rw [dim_map (Y := _ ⊓ _) _ (by exact fun f m => h _ (units j (τ.N i)) f m.1), ← dim_comap basis] at l
    exact (div_le_iff₀ (by have := τ.N_pos i; positivity)).1 l
  · rintro _ ⟨f, m, rfl⟩
    exact ⟨⟨f, m.1, rfl⟩, (Submodule.mem_iInf _).2 fun j => ⟨_, ⟨X.mul_mem m.1 (mon_mem ..) ((add_comm ..).trans (unit_add ..).symm), Ideal.mul_mem_right _ _ m.2⟩, shift ..⟩⟩
  rintro _ ⟨⟨f, i, rfl⟩, k⟩
  refine ⟨f, ⟨i, mem_mark_of_axes (v := H • S.units n) fun j => ?_⟩, rfl⟩
  obtain ⟨g, m, q⟩ := (Submodule.mem_iInf _).1 k j
  have := h _ (units j n) _ (sub_mem m.1 (X.mul_mem i (mon_mem (S.axis j) (H • S.units n)) ((add_comm ..).trans (unit_add ..).symm))) (by rw [map_sub, shift]; exact sub_eq_zero.2 q)
  rw [← sub_eq_zero.1 this]; exact m.2

end Arakelov.Arch
