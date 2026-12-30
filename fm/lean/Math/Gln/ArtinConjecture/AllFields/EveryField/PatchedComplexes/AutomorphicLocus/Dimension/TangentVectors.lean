import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.TraceRigidity
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.LocalCocycles
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus.LocusDimension
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function RankInduction₂ RankInduction₂.InnerPoints TrivSqZeroExt Filter
open scoped DualNumber
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O B R K k G : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing R] [CommRing K] [Field k]
  [Algebra B R] [Algebra B K] [Algebra B k] [TopologicalSpace G]

theorem cont_minor {y : G → Mat n R} (c : ∀ i l, IsCont R (y · i l)) (t j) : IsCont R fun g => minor t j (y g) := IsCont.det fun _ _ => (IsCont.const _).mul (c _ _)
theorem cont_y [Group G] {t} {x : G → El n R} (h : RankInduction₂.IsHom t x) (i l) : IsCont R fun g => (x g).y i l := by
  simpa [ElementCoordinate.val] using (h.cont (.y i l)).add (.const ((1 : Mat n R) i l))

def tm (ι : R →+* K) (t : Fin n → R) (g : El n R) : Mat n K := ι.mapMatrix (toMat t g.y)
theorem trueMatrix_one (ι : R →+* K) (t : Fin n → R) : tm ι t 1 = 1 := by simp [tm]
theorem trueMatrix_mul (ι : R →+* K) (t : Fin n → R) (g h) : tm ι t (groupLaw₂ t g h) = tm ι t g * tm ι t h := by simp only [tm, groupMul_y_eq_algebraMul, toMat_orderMul, map_mul]

variable (B S) in
structure IsMat (r : F.G →* Mat n K) (η : TamePrime F → Fin (n + 1) → K) (J : WildPrime F → (Mat n K)ˣ) : Prop where
  cont : IsCont B r
  unr : ∀ g ∈ inertiaOff F.G S.set, r g = 1
  chart : ∀ v : TamePrime F, r (tau v.1) = 1 + ∑ i, η v i • (r (frob v.1) - 1) ^ i.1
  zero : ∀ v : TamePrime F, v.1 ∉ S.primes → η v = 0
  flag : ∀ (v : WildPrime F) (g : Dec v.1), (J v)⁻¹.1 * r g * (J v).1 ∈ tri n K (up v.1)

section
variable {ι : R →ₐ[B] K} (inj : Injective ι) {t : Fin n → R} (reg : ∀ j, IsRegular (t j))
include inj reg
theorem entry_inj (i l) : Injective (ι.toLinearMap ∘ₗ .mulLeft B (wt t i l)) :=
  inj.comp (show IsRegular (wt t i l) from .prod fun j _ => by split_ifs; exacts [reg j, isRegular_one]).left

theorem element_ext_of_trueMatrix_eq {g h : El n R} (e : tm ι.toRingHom t g = tm ι.toRingHom t h) (a : ∀ j, g.a t j = h.a t j) : g = h := by
  have : g.y = h.y := Matrix.ext fun i l => entry_inj inj reg i l (congrFun₂ e i l)
  exact El.ext this (funext fun j => (reg j).left (by simpa [El.a, this] using a j))

variable [IsCNL B] [IsCNL R] [IsLocalHom (algebraMap B R)]
theorem isHom_of [Group G] {x x' : G → El n R} (h : RankInduction₂.IsHom t x) (a : ∀ g j, (x' g).a t j = (x g).a t j) {r : G → Mat n K} (e : ∀ g, tm ι.toRingHom t (x' g) = r g)
    (one : r 1 = 1) (mul : ∀ g h, r (g * h) = r g * r h) (c : IsCont B r) : RankInduction₂.IsHom t x' := by
  have y i l : IsCont R fun g => (x' g).y i l := .extend (A := B)
    (.of_injective _ (entry_inj inj reg i l) ((c.map (Matrix.entryLinearMap B K i l)).congr fun g => (congrFun₂ (e g) i l).symm)) (IsCont.jacobson_le _)
  refine ⟨element_ext_of_trueMatrix_eq inj reg (by rw [e, one, trueMatrix_one]) (by simp [a, h.one]), fun g g' => element_ext_of_trueMatrix_eq inj reg (by rw [trueMatrix_mul, e, e, e, mul]) (by simp [a, h.mul]), ?_⟩
  rintro (⟨i, l⟩ | j)
  · exact (y i l).sub (.const _)
  have : IsCont R fun g => (x g).a t j := (cont_minor (cont_y h) t j).sub ((IsCont.const _).mul (h.cont (.e j)))
  exact .of_injective (.mulLeft R (t j)) (reg j).left (((cont_minor y t j).sub this).congr fun g => by rw [← a]; exact sub_sub_cancel ..)

omit reg in
theorem isSol_of [Algebra O R] {P : Sol F n R} (s : RankInduction₂.IsSol S P) (w : P.w = 0) (reg : ∀ j, IsRegular (P.t j)) {r η J} (h : IsMat S B r η J)
    {x : F.G → El n R} {c : ∀ v : WildPrime F, Dec v.1 → El n R} {j : WildPrime F → El n R} {η' : TamePrime F → Fin (n + 1) → R}
    (ax : ∀ g l, (x g).a P.t l = (P.x g).a P.t l) (ac : ∀ v g l, (c v g).a P.t l = (P.c v g).a P.t l) (aj : ∀ v l, (j v).a P.t l = (P.j v).a P.t l)
    (ex : ∀ g, tm ι.toRingHom P.t (x g) = r g) (ec : ∀ v g, tm ι.toRingHom P.t (c v g) = (J v)⁻¹.1 * r g * (J v).1) (ej : ∀ v, tm ι.toRingHom P.t (j v) = J v)
    (eη : ∀ v i, ι (η' v i) = η v i) (tors : ∀ (v : WildPrime F) i (χ : Dec v.1 →* R), IsCont R χ → (∀ g, χ g = (c v g).y i i) → ∀ g : Dec v.1, ↑g ∈ Tors v.1 → χ g = 1) :
    letI Q : Sol F n R := ⟨⟨⟨P.w, fun v g i => (c v g).y i i⟩, P.t, c⟩, x, η', j⟩
    RankInduction₂.IsSol S Q ∧ ∀ a, Cond.Eqn O {} Q.toLoc a → a = 0 := by
  have hc v := isHom_of inj reg (s.comp v) (ac v) (ec v) (by simp) (by simp [mul_assoc])
    (((IsCont.const _).mul (h.cont.comp continuous_subtype_val)).mul (.const _))
  have tr v g : (c v g).y ∈ tri n R (up v.1) := fun i l o => (injective_iff_map_eq_zero _).1 (entry_inj inj reg i l) _ ((congrFun₂ (ec v g) i l).trans (h.flag v g i l o))
  have ch v i : RankInduction₂.IsChar fun g => (c v g).y i i := by
    have m g g' : (c v (g * g')).y i i = (c v g).y i i * (c v g').y i i := by rw [(hc v).mul]; exact (triangularAlgebraMul_mem_triangular _ (tr v g) (tr v g')).2 i
    exact ⟨m, cont_y (hc v) i i, tors v i ⟨⟨fun g => (c v g).y i i, by simp [(hc v).one]⟩, m⟩ (cont_y (hc v) i i) fun _ => rfl⟩
  refine ⟨⟨⟨ch, hc, fun v g m => ⟨(FlaggedLoci.det_tri _ (tr v g)).trans (Finset.prod_eq_one fun i _ => (ch v i).tors g m), fun l => (ac v g l).trans ((s.tors v g m).2 l)⟩⟩,
    isHom_of inj reg s.rep ax ex r.map_one r.map_mul h.cont, fun g m => element_ext_of_trueMatrix_eq inj reg (by rw [trueMatrix_one, ← h.unr g m, ex]) (by simp [ax, s.unr g m]), fun v => ?_,
    fun v m => funext fun i => inj (by simp [eη, h.zero v m]),
    fun v g => element_ext_of_trueMatrix_eq inj reg (by simp only [trueMatrix_mul, ex, ec, ej, mul_assoc, Units.mul_inv_cancel_left]) fun l => by simpa [ax, ac, aj] using congrArg (·.a P.t l) (s.frame v g)⟩, ?_⟩
  · have e t η (y : Mat n R) : toMat t (1 + orderPolyShift t η y) = 1 + ∑ i, η i • (toMat t y - 1) ^ i.1 := by
      simp only [← Ot.mat_of, orderPolyShift, map_add, map_sum, map_smul, Ot.of_opow, map_pow, map_sub, Ot.of_one, map_one]
    have : tm ι.toRingHom P.t (x (tau v.1)) = ι.toRingHom.mapMatrix (toMat P.t (1 + orderPolyShift P.t (η' v) (x (frob v.1)).y)) := by
      rw [ex, h.chart, ← ex]; simp only [e, map_add, map_one, map_sum, InnerPoints.map_smul', map_pow, map_sub, ← eη]; rfl
    exact Matrix.ext fun i l => entry_inj inj reg i l (congrFun₂ this i l)
  intro a e
  cases e with
  | w => exact w
  | tri v g i l o => exact tr v g i l o
  | chr => exact sub_self _
  | tors v g l m => exact (reg l).left (by simpa [El.a, minor_tri _ (tr v g), fun i => (ch v i).tors g m] using (ac v g l).trans ((s.tors v g m).2 l))
  | cut _ _ _ _ a => simp [Across] at a
  | _ => contradiction
end

variable (B) in
def dmap (c : K) : B[ε] →ₐ[B] K[ε] where
  toFun x := inl (algebraMap B K x.fst) + inr (c * algebraMap B K x.snd)
  map_one' := by simp
  map_zero' := by simp
  map_mul' x y := by ext <;> simp; ring
  map_add' x y := by ext <;> simp [mul_add]
  commutes' x := by simp [algebraMap_eq_inl']
@[simp] theorem fst_dmap_eq_algebraMap (c : K) (x) : (dmap B c x).fst = algebraMap B K x.fst := add_zero _
@[simp] theorem snd_dmap_eq_mul_algebraMap (c : K) (x) : (dmap B c x).snd = c * algebraMap B K x.snd := zero_add _

variable [IsDomain B] [IsFractionRing B k]
variable (B) in
def den : Filter B where
  sets := {s | ∃ u ≠ 0, ∀ v ≠ 0, u ∣ v → v ∈ s}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨u, a, b⟩ l => ⟨u, a, fun v c d => l (b v c d)⟩
  inter_sets := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, mul_ne_zero a a', fun v c d => ⟨b v c (dvd_of_mul_right_dvd d), b' v c (dvd_of_mul_left_dvd d)⟩⟩

theorem bounded {z : G → k} (c : IsCont B z) : ∀ᶠ u in den B, ∀ g, ∃ b, (algebraMap B k u)⁻¹ * algebraMap B k b = z g := by
  obtain ⟨N, fg, m, -⟩ := c
  obtain ⟨a, a0, H⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors B) fg
  refine ⟨a, nonZeroDivisors.ne_zero a0, fun v ne ⟨w, e⟩ g => ?_⟩
  obtain ⟨b, hb⟩ := H _ (m g)
  exact ⟨b * w, (inv_mul_eq_iff_eq_mul₀ (by simpa)).2 (by rw [e, map_mul, map_mul, hb, Algebra.smul_def, mul_right_comm])⟩

theorem exists_lift {t : Fin n → B} (ht : ∀ j, t j ≠ 0) (x : G → El n B) {r : G → Mat n k[ε]} (c : IsCont B r) (e : ∀ g, fs (r g) = tm (algebraMap B k) t (x g)) :
    ∀ᶠ u in den B, ∀ g, ∃ y : El n B[ε], y.map fst = x g ∧ (∀ j, y.a (algebraMap B _ ∘ t) j = ((x g).map (algebraMap B _)).a (algebraMap B _ ∘ t) j) ∧
      tm (dmap B (algebraMap B k u)⁻¹).toRingHom (algebraMap B _ ∘ t) y = r g := by
  obtain ⟨T, T0, dv⟩ : ∃ T ≠ 0, ∀ j, t j ∣ T := ⟨∏ j, t j, Finset.prod_ne_zero_iff.2 fun j _ => ht j, fun j => Finset.dvd_prod_of_mem _ (by simp)⟩
  choose q hq using dv
  have c i l : IsCont B fun g => (r g i l).snd * (algebraMap B k (wt t i l * T))⁻¹ :=
    ((c.map (Matrix.entryLinearMap B _ i l)).map ((sndHom k k).restrictScalars B)).mul (.const _)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun l => bounded (c i l)] with u H g
  choose b hb using fun i l => H i l g
  obtain ⟨y, y₁, y₂⟩ : ∃ y : Mat n B[ε], (∀ i l, (y i l).fst = (x g).y i l) ∧ ∀ i l, (y i l).snd = b i l := ⟨.of fun i l => inl ((x g).y i l) + inr (b i l), by simp⟩
  refine ⟨⟨y.map (dmap B T), fun j => inl ((x g).e j) + inr (q j * (minor (algebraMap B _ ∘ t) j y).snd)⟩, by ext <;> simp [y₁], fun j => ?_, ?_⟩
  · have a : minor (algebraMap B _ ∘ t) j (y.map (dmap B T)) = dmap B T (minor (algebraMap B _ ∘ t) j y) := by
      simpa [comp_def] using (map_minor (algebraMap B _ ∘ t) (dmap B T).toRingHom j y).symm
    have b : (minor (algebraMap B _ ∘ t) j y).fst = minor t j (x g).y := (map_minor _ (fstHom B B B).toRingHom j y).trans (congrArg (minor t j) (Matrix.ext y₁))
    rw [← Rep.map_a]; simp only [El.a, a]
    generalize minor (algebraMap B _ ∘ t) j y = m at b
    ext <;> simp [b, algebraMap_eq_inl, hq j, mul_assoc, -DualNumber.inr_eq_smul_eps] <;> ring
  simp only [← Matrix.ext_iff, tm, RingHom.mapMatrix_apply, Matrix.map_apply, toMat_apply, ← map_wt, fs_apply] at e ⊢
  intro i l
  have := (eq_mul_inv_iff_mul_eq₀ (by simpa [T0] using wt_notMem (𝔭 := ⊥) ht i l)).1 (hb i l)
  ext <;> simp [algebraMap_eq_inl', y₁, y₂, e, ← this]; ring

variable [IsCNL B] [CharZero B] [Algebra O B] (hp : (p : B) ∈ maximalIdeal B)
include hp

theorem dual_tors {v : F.Prime} (χ : Dec v →* B[ε]) (c : IsCont B[ε] χ) {g} (m : g.1 ∈ Tors v) (e : (χ g).fst = 1) : χ g = 1 := by
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  have inv g : (χ g).fst * (χ g⁻¹).fst = 1 := by rw [← fst_mul, ← map_mul]; simp
  have f : IsCont B fun g => (χ g).fst := (cont_snd (c.mul (.const ε))).congr (by simp)
  obtain ⟨a, a0, z⟩ := LociLemmas.hom_tors (u := fun g => (χ g).snd * (χ g⁻¹).fst) ((cont_snd c).mul (f.comp continuous_inv))
    (fun g h => by simp; linear_combination (χ h).snd * (χ h⁻¹).fst * inv g + (χ g).snd * (χ g⁻¹).fst * inv h) hp m
  exact TrivSqZeroExt.ext e (by simpa [a0, right_ne_zero_of_mul_eq_one (inv g)] using z)

theorem exists_sol {P : Sol F n B} (s : RankInduction₂.IsSol S P) (fl : ∀ a, Cond.Eqn O {} P.toLoc a → a = 0) (ht : ∀ j, P.t j ≠ 0) {r η J} (h : IsMat S B r η J)
    (er : ∀ g, fs (r g) = tm (algebraMap B k) P.t (P.x g)) (eη : ∀ v i, (η v i).fst = algebraMap B k (P.η v i)) (eJ : ∀ v, fs (J v).1 = tm (algebraMap B k) P.t (P.j v)) :
    ∃ u ≠ 0, ∃ Q : Sol F n B[ε], (RankInduction₂.IsSol S Q ∧ ∀ a, Cond.Eqn O {} Q.toLoc a → a = 0) ∧ Q.map fst = P ∧
      (∀ g, dmap B u (Q.mat g).trace = (r g).trace) ∧ ∀ v i, dmap B u (Q.η v i) = η v i := by
  have a := exists_lift ht P.x h.cont er
  have b v := exists_lift ht (P.c v) (r := fun g => (J v)⁻¹.1 * r g * (J v).1) (((IsCont.const _).mul (h.cont.comp continuous_subtype_val)).mul (.const _)) fun g => by
    rw [map_mul, map_mul, mul_assoc, er, eJ, ← trueMatrix_mul, s.frame, trueMatrix_mul, ← eJ, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  have c v := exists_lift ht (fun _ : Unit => P.j v) (.const (J v).1) fun _ => eJ v
  have d (v : S.primes) (m : ¬ Wild v.1) := eventually_all.2 fun i => bounded (B := B) (G := Unit) (.const (η ⟨v, m⟩ i).snd)
  obtain ⟨u, u0, H⟩ := a.and ((eventually_all.2 b).and ((eventually_all.2 c).and (eventually_all.2 fun v => eventually_all.2 (d v))))
  obtain ⟨a, b, c, d⟩ := H u u0 dvd_rfl
  clear H
  have u0 : (algebraMap B k u)⁻¹ ≠ 0 := by simpa
  generalize (algebraMap B k u)⁻¹ = u at a b c d u0
  have d (v : TamePrime F) i : ∃ z : B[ε], z.fst = P.η v i ∧ dmap B u z = η v i := by
    by_cases m : v.1 ∈ S.primes; swap; · exact ⟨0, by simp [s.η_zero v m, h.zero v m]⟩
    obtain ⟨b, e⟩ := d ⟨v, m⟩ v.2 i ()
    exact ⟨inl (P.η v i) + inr b, by simp, by ext <;> simp [-DualNumber.inr_eq_smul_eps, eη, e]⟩
  choose j fj aj ej using fun v => c v ()
  choose x fx ax ex using a
  choose c fc ac ec using b
  choose η' fη eη using d
  have inj : Injective (dmap B u) := fun x y e => TrivSqZeroExt.ext (by simpa using congrArg fst e) (by simpa [u0] using congrArg snd e)
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  have : IsLocalHom (algebraMap B B[ε]) := ⟨fun _ => isUnit_inl_iff.1⟩
  have dg v g i : ((c v g).y i i).fst = P.δ v g i := (congrArg (·.y i i) (fc v g)).trans (sub_eq_zero.1 (fl _ (.chr v g i)))
  have reg j : IsRegular (inl (P.t j) : B[ε]) := isLeftRegular_iff_isRegular.1 fun x y e =>
    TrivSqZeroExt.ext (by simpa [ht] using congrArg fst e) (by simpa [ht] using congrArg snd e)
  refine ⟨u, u0, _, isSol_of inj (s.map (algebraMap B B[ε])) ((congrArg (algebraMap B B[ε]) (fl _ .w)).trans (map_zero _)) reg h ax ac aj ex ec ej eη
    fun v i χ c e g m => dual_tors hp χ c m (by rw [e, dg]; exact (s.chr v i).tors g m), ?_, fun g => ?_, eη⟩
  · exact Sol.ext rfl (funext₃ dg) rfl (funext₂ fc) (funext fx) (funext₂ fη) (funext fj)
  · rw [← ex]; exact AddMonoidHom.map_trace ..

omit hp [IsDomain B] [CharZero B] in
theorem tan_of_sol (f : 𝒰 O F n →ₐ[O] B) [IsLocalHom f] {𝔠 : RankInduction₂.Cond F} {Q : Sol F n B[ε]} (s : RankInduction₂.IsSol S Q ∧ ∀ a, 𝔠.Eqn O Q.toLoc a → a = 0) (red : Q.map fst = (uS O F n).map f) :
    ∃ d ∈ Tan f (𝔠.all O n S), (∀ g, d ((uS O F n).mat g).trace = (Q.mat g).trace.snd) ∧ ∀ v i, d ((uS O F n).η v i) = (Q.η v i).snd := by
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  obtain ⟨φ, _, -⟩ := FlaggedLoci.exists_dual (Tan f ∅).zero_mem
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom φ
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have co a : fstHom O B B (Q.co a) = f (Ser.X O a) := by rw [← Rep.sol_co_map, show Q.map (fstHom O B B) = _ from red, Rep.sol_co_map, uS, Rep.sol_co_of]
  obtain ⟨ψ, rfl⟩ : ∃ ψ : 𝒰 O F n →ₐ[O] B[ε], (uS O F n).map ψ = Q := ⟨_, Sol.map_hom fun a u => Ser.X_mem (O := O) a (.of_map f _ (co a ▸ u.map _))⟩
  have k₁ r : (ψ r).fst = f r := AlgHom.congr_fun (Ser.hom_ext f ((fstHom O B B).comp ψ) fun a => by rw [← co, Rep.sol_co_map, uS, Rep.sol_co_of]; rfl).symm r
  have : IsLocalHom ψ := ⟨fun r u => .of_map f _ (k₁ r ▸ isUnit_iff_isUnit_fst.1 u)⟩
  have le : 𝔠.all O n S ≤ RingHom.ker ψ := sup_le ((sols_le_ker ψ).2 s.1) ((Ideal.map_eq_bot_iff_le_ker ψ).1 ((Cond.map_ideal ..).trans (Ideal.span_eq_bot.2 s.2)))
  exact ⟨(sndHom B B).restrictScalars O ∘ₗ ψ.toLinearMap, ⟨fun a b => by simp [k₁, mul_comm (f b)], fun r m => congrArg snd (le m)⟩,
    fun g => congrArg snd ((AddMonoidHom.map_trace ψ _).trans (congrArg Matrix.trace (map_toMat _ ψ.toRingHom _))), fun _ _ => rfl⟩

end ArtinAllFields.EF.Sh.AutomorphicLocus.LocusDimension
