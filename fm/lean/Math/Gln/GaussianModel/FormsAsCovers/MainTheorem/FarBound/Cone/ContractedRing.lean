import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.SubquotientBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.BranchBox
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LinkedModels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Retraction

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Filter Topology Wild.Base
open Model.Over hiding Fn
open Grand.Variety (Consts emb)
open Boxes (Surface Cross Sheet)
open FormsAsCovers.Graph (Meets)
open scoped Pointwise

section

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] (S : Surface K F P) (R : P → ℝ) {f s : P → ℝ} {r w M : ℕ} {D₀ : S.Excess}

def contracted : Subring F where
  carrier := {x | ∃ n : ℕ, x ∈ S.sec (n • R⁺)}
  mul_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, add_nsmul R⁺ m n ▸ S.mul a b⟩
  one_mem' := ⟨0, by simpa using S.one⟩
  add_mem' := fun ⟨m, a⟩ ⟨n, b⟩ =>
    ⟨m + n, add_mem (S.mono (nsmul_le_nsmul_left (posPart_nonneg R) le_self_add) a) (S.mono (nsmul_le_nsmul_left (posPart_nonneg R) le_add_self) b)⟩
  zero_mem' := ⟨0, zero_mem _⟩
  neg_mem' := Exists.imp fun _ => neg_mem

variable {S} (X : Cross S f)

def twists (w : ℕ) : Degrees K F where
  sec c := {x | ∃ n : ℕ, x ∈ S.sec ((c * w) • X.A + n • R⁺)}
  const c a := ⟨0, by rw [zero_smul, add_zero]; exact X.degrees.const (c * w) a⟩
  mul := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, S.mono (le_of_eq (by module)) (S.mul a b)⟩
  copy g _ _ := Exists.imp fun _ => S.copy g

variable {R X}

theorem areTwists (l : R⁺ ≤ X.A) : AreTwists X.degrees (twists R X (w + 1)) (contracted S R) (w + 1) :=
  ⟨fun _ ⟨n, m⟩ => ⟨⟨n, by simpa using m⟩, n, S.mono (nsmul_le_nsmul l X.nonneg (Nat.le_mul_of_pos_right n w.succ_pos)) m⟩, fun _ _ m => ⟨0, by rwa [zero_smul, add_zero]⟩⟩

variable (X) (mem : s ∈ S.cone) (le : s ∈ Set.Icc 0 X.A)

def widen : Cross S f := { X with
  A := X.A + s
  mem := add_mem X.mem mem
  nonneg := add_nonneg X.nonneg le.1
  band := X.band.imp (S.congr <| add_mem · mem) (S.congr <| add_mem · mem)
  fibre := X.fibre.imp (S.congr <| add_mem · mem) (S.congr <| add_mem · mem)
  apart := funext fun p => by
    have a := congrFun X.apart p; have b := le.1 p; have c := le.2 p
    simp only [Pi.inf_apply, Pi.add_apply, Pi.zero_apply] at a b ⊢; clear * - a b c; grind only [min_def]
  fast := X.fast.imp_right (.imp_right (.imp_right (le_add_of_le_of_nonneg · le.1))) }

theorem top_widen (B : Sheet S r D₀) : (widen X mem le).top B = X.top B := funext fun D =>
  (iSup_le fun n => B.rows.bundle.row_le_loc X.toChart (2 * n) ((add_le_add le_rfl (nsmul_le_nsmul_right (add_le_add (le_refl X.A) le.2) n)).trans_eq (by module))).antisymm
    (iSup_mono fun n => B.rows.mono (add_le_add le_rfl (nsmul_le_nsmul_right (le_add_of_nonneg_right le.1) n)))

theorem bot_widen (B : Sheet S r D₀) (a b D) : (widen X mem le).bot B a b D = X.bot B a b D := congr($(top_widen X mem le B) _ ⊔ $(top_widen X mem le B) _)

theorem contracts [Divisors P] {u v q x ξ j Λ} (h : Long.Crosses S u v q x ξ) (b : Long.IsBranch u v ((u + j • v⁺) ⊔ q) j) (l : j < Λ) (le) (B : Sheet S r D₀) (big : r < M) :
    Contracts (contracted S ((u + j • v⁺) ⊔ q)) M (widen (h.cross Λ) mem le) B := by
  have more : (h.cross Λ).A ≤ (widen _ mem le).A := le_add_of_nonneg_right le.1
  refine ⟨fun _ => .imp fun n m => S.mono (nsmul_le_nsmul_right (((le_add_of_nonneg_right (posPart_nonneg v)).trans (h.bounds l).1).trans more) n) m,
    fun k D m => iSup₂_le fun _ ⟨n, i⟩ => (B.rows.keeps D (nsmul_mem (S.sup_mem h.mem_branch (zero_mem _)) n) i).trans ((h.row_le B.rows.bundle b l m k n).trans ?_)⟩
  rw [top_widen]; exact sup_le_sup_right (B.rows.mono (add_le_add le_rfl (nsmul_le_nsmul more (widen _ mem le).nonneg (by nlinarith)))) _

end

section

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {D E v : P → ℝ} {ξ : (Fn Y)ˣ}

set_option maxHeartbeats 800000 in
open Diagonal Grand.Variety in
theorem tendsto_terms (c : IsConvex D) : Tendsto Y.embed (((Y.nearby D).comap mk₂).bind (Filter.map · iteratedPairUltrafilter)) (Y.nearby D) := nearby_of_fractions c fun U u V v ε p => by
  have exact {D Q W} (q : X.Near D Q) (s : Y.Ring) (m : ∀ n, s n ∈ (Y.variety n).𝒜 (Q n)) (w : W ∈ Y.nearby D) : ∃ z, mk₂ z = Y.fn s ∧ ∀ᶠ j in iteratedPairUltrafilter, Y.embed (z j) ∈ W := by
    choose z e using fun n => UltraPower.mk_surjective late (s n)
    obtain ⟨δ, p, k⟩ := exists_mem_nearby q.1 w
    refine ⟨z.uncurry, congrArg _ (funext e), eventually_pair_iff_eventually_eventually.2 ((q.lim δ p).mono fun n l => ?_)⟩
    exact ((((Y.variety n).mk_mem_iff (s := z n) (D := Q n)).1 (Set.mem_of_eq_of_mem (e n) (m n))).eventually
      (eventually_nearby (q.2 n) (k _ (X.isConvex (q.2 n)) fun p => sub_le_iff_le_add'.1 (le_of_abs_le (l p))))).mono fun _ h => h _ (Submodule.subset_span ⟨_, rfl, rfl⟩)
  obtain ⟨t, ⟨pos, l⟩, u, v⟩ := (Eventually.and (Ioc_mem_nhdsGT (div_pos p four_pos)) ((eventually_mem_nearby Wild.Base.convex_zero (X.isConvex_first.nsmul' 3) u).and
    (eventually_mem_nearby c (X.isConvex_first.nsmul' 3) v))).exists
  have big := X.isBig_first.smul pos
  obtain ⟨N, n⟩ := X.exists_near big.convex; obtain ⟨Q, q⟩ := X.exists_near c
  have clear {D Q s} (q : X.Near D Q) (m : s ∈ Y.all.sec D) := Summit.Free.exists_terms (s := s) (g := 1) (q.add n) n big.pos le_rfl
    (by rw [map_one, Module.End.one_eq_id, Submodule.map_id, Rk.eq_zero (Summit.Free.map_Γ_le m _)]; exact zero_le)
  refine eventually_bind.2 (Eventually.mono (preimage_mem_comap ((hasBasis_nearby D).mem_of_mem pos)) fun s ⟨τ, m, b, k, unit, near⟩ => eventually_map.2 ?_)
  obtain ⟨x, τ', mx, mτ, ux, e⟩ := clear n m
  obtain ⟨y, b', my, mb, uy, f⟩ := clear ((q.add n).add n) (Y.all.mul k ((Tests.Tower.mem_sec (T := Y.tower) n).2 (.of_mem mx)))
  obtain ⟨σ, eσ, u⟩ := exact ((n.add n).add n) (τ' * y) (fun i => (Y.variety i).mul_mem (mτ i) (my i)) (by convert u using 2; module)
  obtain ⟨β, eβ, v⟩ := exact (((q.add n).add n).add n) b' mb (by convert v using 2; module)
  rw [one_mul] at e f; rw [sub_zero] at ux uy; subst e f
  have first : 1 - t ≤ ‖mk₂ σ‖ := by rw [eσ, map_mul, map_mul]; linarith [rank_sylvester (Y.fn τ) (Y.fn x), rank_sylvester (Y.fn τ * Y.fn x) (Y.fn y)]
  have second : ‖mk₂ (s * σ - β)‖ ≤ t := by simp only [map_sub, map_mul, eσ, eβ, ← mul_assoc, ← sub_mul]; exact (rank_mul_le_left ..).trans ((rank_mul_le_left ..).trans near)
  filter_upwards [u, v, (tendsto_mk₂ σ).eventually_const_le (u := 1 - 2 * t) (by linarith), (tendsto_mk₂ (s * σ - β)).eventually_le_const (u := 2 * t) (by linarith)] with q u v x y
  obtain ⟨r, i⟩ := Line.exists_near_inverse (σ q)
  refine ⟨_, u, _, v, Y.embed r, ?_, .inl ?_⟩
  · rw [← map_mul, ← map_one Y.embed, ← map_sub, OpHom.rank_map]; linarith
  rw [← map_mul, ← map_sub, OpHom.rank_map, show s q - β q * r = (s * σ - β) q * r - s q * (σ q * r - 1) by simp [sub_mul, mul_sub, mul_assoc]]
  grw [norm_sub_le, rank_mul_le_left _ r, rank_mul_le_right (s q)]; linarith

theorem sec_split (c : IsConvex D) (k : IsConvex E) {s t} (a : t ∈ Y.wideSec D) (b : low Y s - t ∈ Y.wideSec E) : s ∈ sec Y D ⊔ sec Y E := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective tripleUltrafilter s; obtain ⟨t, rfl⟩ := mk₃_surjective t
  rw [low_mk, ← map_sub, Line.mk₃_mem_wide k] at b; rw [Line.mk₃_mem_wide c] at a
  obtain ⟨z, lim⟩ := Summit.Free.exists_tendsto (l := tripleUltrafilter.toFilter) (ℓ := Y.nearby D ×ˢ Y.nearby E) (fun q (z : Y.F) => (Y.embed z, Y.embed (s q - z))) fun W m => by
    obtain ⟨U, u, V, v, sub⟩ := mem_prod_iff.1 m
    filter_upwards [a.eventually (eventually_comap.1 (eventually_bind.1 (tendsto_terms c u))), b.eventually (eventually_comap.1 (eventually_bind.1 (tendsto_terms k v)))] with q a b
    obtain ⟨z, e⟩ := mk₂_surjective (t q)
    obtain ⟨j, h⟩ := ((eventually_map.1 (a z e)).and (eventually_map.1 (b ((fun _ => s q) - z) (by rw [map_sub, e]; rfl)))).exists
    exact ⟨z j, sub h⟩
  exact Submodule.mem_sup.2 ⟨_, (mk_mem_sec c).2 lim.fst, _, (mk_mem_sec (a := s - z) k).2 lim.snd, by rw [← map_add, add_sub_cancel]⟩

theorem sec_le (h : IsMonomial Y v ξ) (c : IsConvex D) {G : AddSubgroup (Fn Y)} (l : ∀ i : ℕ, ∀ s ∈ sec Y (D + (d + 1) • v⁺), ξ.1 ^ i * s ∈ G) (n : ℕ) :
    ∀ i : ℕ, ∀ s ∈ sec Y (D + (d + 1 + n) • v⁺), ξ.1 ^ i * s ∈ G := by
  induction n with
  | zero => exact l
  | succ n ih =>
  intro i s m
  have k := c.plus (h.poles (d + 1 + n))
  obtain ⟨a, x, b, y, e⟩ := Fibres.Finer.skoda (F := Y.wide) rfl (c.plus (h.poles n)) h.convex Wild.Base.convex_zero 1 1
    (wideSec_mono (by rw [← posPart_def]; exact le_of_eq (by module)) (mem_sec.1 m))
  obtain ⟨a, x, b, y, rfl⟩ := Submodule.mem_sup.1 <| sec_split (s := s) (h.convex.plus k) k (wideSec_mono (by rw [← posPart_def]; exact le_of_eq (by module)) x)
    (Set.mem_of_eq_of_mem (by grind) (wideSec_mono (by rw [← posPart_def]; exact le_of_eq (by module)) y))
  simpa [mul_add, pow_succ, mul_assoc] using add_mem (ih (i + 1) _ (sec_mono (neg_add_cancel_left ..).le (sec_mul h.inv_mem x))) (ih i b y)

end

variable {P : Type} [Meets 1 P] {X : Model P 2} {Y : X.Over} {C : Wild.Base.Cone P} {f v R : P → ℝ} {Z : Cross (surface Y C) f} {w M : ℕ}

theorem generates {ξ} {k c e : ℕ} (h : IsMonomial Y v ξ) (scalar : Lies ∅ ξ.1) (convex : IsConvex R) (fibre : k • v = f - Z.z) (le : v⁺ ≤ Z.A) (under : R⁺ ≤ Z.A)
    (ge : Z.A ≤ c • R⁺ + e • v⁺) (big : 3 ≤ w) :
    Generates (twists R Z w) Z ξ.1 := by
  have pos : IsConvex R⁺ := Divisors.sup_mem convex Wild.Base.convex_zero
  refine ⟨scalar, sec_mono ((le_posPart v).trans (le.trans (one_smul ..).ge)) h.mem, ⟨k, fibre ▸ (h.pow k).mem⟩, fun n s m => ?_⟩
  simpa using sec_le h (pos.nsmul' (n * c)) (G := .closure _) (fun i s m => AddSubgroup.subset_closure (Set.mul_mem_mul (s := (Submonoid.powers ξ.1 : Set (Fn Y))) (a := ξ.1 ^ i) ⟨i, rfl⟩
    (show s ∈ {x | ∃ m, x ∈ Z.degrees.sec m} ∩ (twists R Z w).sec 1 from ⟨⟨n * c + (2 + 1), sec_mono (by grw [add_nsmul Z.A, nsmul_le_nsmul_right le, nsmul_le_nsmul_right under]) m⟩,
      n * c, sec_mono ((add_comm ..).trans_le (add_le_add (nsmul_le_nsmul le Z.nonneg (by omega)) le_rfl)) m⟩))) (n * e) 0 s
    (sec_mono (((nsmul_le_nsmul_right ge n).trans (le_add_of_nonneg_right (nsmul_nonneg (posPart_nonneg v) 3))).trans_eq (by module)) m)

theorem isContracted (π : Pencils Y) (vol : X.vol = Tests.volume) (poles fibre fast) (eq : π.v⁺ = f) (le : π.u⁺ ≤ Z.A) (a : Z.Under 1 π.u⁺) (b : Z.Under 1 f) (big : 900 ≤ M)
    (small : dot Z.A Z.A ≤ M) (meet : 1 ≤ M * π.area) {𝔠} (h : Contracts 𝔠 M Z (π.reference vol Z poles fibre fast).sheet) : IsContracted 𝔠 M π.u⁺ (π.reference vol Z poles fibre fast) := by
  have area : π.area = dot π.u⁺ f := by
    have := π.vol; simp only [vol, volume_eq, eq] at this
    have x := this 1 1; have y := this 1 0; have z := this 0 1
    simp [dot_comm f π.u⁺] at x y z; linarith
  exact ⟨⟨⟨a.1, posPart_nonneg _, le, fun _ _ => sec_mono (by rw [Pencils.deg, eq])⟩, a, b, big, small, meet.trans_eq (congrArg _ area)⟩, h,
    fun _ _ => row_le_rows (π.convex ..) (by rw [Pencils.deg, eq]), area.trans (mul_one _).symm⟩

end FormsAsCovers.Summit.Far.Cone
