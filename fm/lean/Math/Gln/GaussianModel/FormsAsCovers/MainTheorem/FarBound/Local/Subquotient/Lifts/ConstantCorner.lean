import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.CoordinateRelation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.DeepLatticeWords

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃.Sheet
open CategoryTheory FormsAsCovers.Summit.Far.Line GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety
open Grand.Limit (Divisors)
open FormsAsCovers.Bound.Flat (Values)
open Words (Pair length)

variable {P A A' K Ψ E : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (Summit.convex P).Convex} {𝒱 : Values} [AddCommGroup A] [Module 𝒱.R A]
  [AddCommGroup A'] [Module 𝒱.R A'] (M : Sheet A X H 𝒱) {x y : Mat_ (Row X H)} {a b : Deg H} {s : X.self.Fn}

def Equal (U V : Submodule 𝒱.R A) : Prop := length 𝒱 U V = 0 ∧ length 𝒱 V U = 0

theorem Equal.congr {U V U' V' : Submodule 𝒱.R A} (h : Equal U U') (k : Equal V V') : length 𝒱 U V = length 𝒱 U' V' := by
  apply le_antisymm
  · grw [(length 𝒱).triangle U U' V, (length 𝒱).triangle U' V' V, h.1, k.2, zero_add, add_zero]
  grw [(length 𝒱).triangle U' U V', (length 𝒱).triangle U V V', h.2, k.1, zero_add, add_zero]

theorem Equal.pi {ι : Type} [Fintype ι] {U V : ι → Submodule 𝒱.R A} (h : ∀ i, Equal (U i) (V i)) : Equal (.pi .univ U) (.pi .univ V) := by
  classical simp only [Equal] at h ⊢; simp [Gauge.pi, h]

theorem Equal.map {U V : Submodule 𝒱.R A} (h : Equal U V) (f : A →ₗ[𝒱.R] A') : Equal (U.map f) (V.map f) :=
  h.imp (fun h => bot_unique ((Gauge.map_le ..).trans h.le)) fun h => bot_unique ((Gauge.map_le ..).trans h.le)

theorem map_pi {ι : Type} (U : ι → Submodule 𝒱.R A) (f : A →ₗ[𝒱.R] A') : (Submodule.pi .univ U).map (f.compLeft ι) = .pi .univ fun i => (U i).map f :=
  SetLike.coe_injective (Set.piMap_image_univ_pi (fun _ => f) (U ·))

theorem lin_comm {M} {M' : Sheet A' X H 𝒱} (π : A →ₗ[𝒱.R] A') {f : x ⟶ y} (comm : ∀ i j v, π (hom M (f i j) v) = M'.hom (f i j) (π v)) :
    π.compLeft _ ∘ₗ M.lin f = M'.lin f ∘ₗ π.compLeft _ := LinearMap.ext fun _ => funext fun _ => by simp [lin_apply, comm]

theorem rank_congr {M' : Sheet A' X H 𝒱} (π : A →ₗ[𝒱.R] A') (comm : ∀ ⦃D s⦄, s ∈ Diagonal.secs X D → ∀ v, π (M.u s v) = M'.u s (π v))
    (hi : ∀ a, Equal ((M.row a).hi.map π) (M'.row a).hi) (lo : ∀ a, Equal (M.row a).lo ((M'.row a).lo.comap π)) (f : x ⟶ y) : M.rank f = M'.rank f := by
  refine congrArg ENNReal.toReal (.trans ?_ (((Equal.pi fun i => hi (x.X i).deg).map (M'.lin f)).congr (V := (M'.rows y).lo) (by simp [Equal])))
  rw [← map_pi, ← Submodule.map_comp, ← lin_comm (M := M) π fun i j => comm (f i j).2, Submodule.map_comp, Gauge.map_left _ (π.compLeft _)]
  rw [show (M'.rows y).lo.comap (π.compLeft _) = .pi .univ fun i => (M'.row (y.X i).deg).lo.comap π from SetLike.ext fun _ => .rfl]
  exact Equal.congr (by simp [Equal, piPair]) (Equal.pi fun i => lo (y.X i).deg :)

variable [OpField K] [OpField Ψ] [OpField E] [Consts K Ψ] (act : E →+* Module.End 𝒱.R A) (c : Ψ →ₒ E) (u : X.self.Fn →+* E) (J : Site ↪ Site) (𝓐 : Set E)
local notation "𝐜" k:max => c (emb K Ψ k)

def onSpace (W : Pair A 𝒱) : W.ring →+* End (spaceOf W) :=
  have s (x : W.ring) : Sends W W x.1 := ⟨x.2.1, x.2.2⟩
  .mk' ⟨⟨(onPairs W W ·.1), onPairs_id (s 1) (by simp)⟩, fun x y => ((s y).comp_eq (s x)).symm⟩ fun x y => (s x).add_eq (s y)

theorem real_cut {φ : Ψ →+* Module.End 𝒱.R A} {T U Z} {e : K} (hi : IsFull K φ T U) (lo : IsFull K φ T Z) (count : T.Countable) (size : length 𝒱 U Z ≠ ⊤) (away : Lies Tᶜ e) :
    (length 𝒱).real (U.map (φ (emb K Ψ e))) Z = ‖e‖ * (length 𝒱).real U Z := by
  obtain ⟨Q, sub, k, on⟩ := away.exists_countable
  obtain ⟨J, fix, off⟩ := exists_avoiding count (Set.subset_compl_comm.1 sub) fun c => sites_large (by simpa using c.union k)
  have l (a : K) : Lies Tᶜ (move J a) := (lies_move J (Nominal.lies a)).mono (Set.image_subset_iff.2 fun t _ => off t)
  let χ := (onSpace ⟨U, Z, size⟩).comp ((φ.comp ((emb K Ψ).toRingHom.comp (moveHom J))).codRestrict _ fun a => ⟨hi _ (l a), lo _ (l a)⟩)
  have mul {a b c} (h : a * b = c) : χ b ≫ χ a = χ c := h ▸ (χ.map_mul a b).symm
  have key := RamanujanBound.rank_unique (r := fun a => RamanujanBound.rank (χ a)) (fun _ _ => mul rfl ▸ RamanujanBound.rank_comp_le_right ..) (fun _ _ => mul rfl ▸ RamanujanBound.rank_comp_le_left ..)
    (fun a b c d => (congrArg _ (χ.map_add ..)).trans (RamanujanBound.rank_add_of_orthogonal _ _ (mul a) ((mul d).trans χ.map_zero) ((mul d).trans χ.map_zero) (mul b))) e
  have each a : RamanujanBound.rank (χ a) = (length 𝒱).real (U.map (φ (emb K Ψ (moveHom J a)))) Z := Sends.rank_eq ⟨hi _ (l a), lo _ (l a)⟩
  simp only [each] at key
  rwa [moveHom_apply, move_eq_self J on fun t m => fix t (not_not.2 m), mul_comm, map_one, map_one, map_one, Module.End.one_eq_id, Submodule.map_id] at key

variable {𝓐} in
theorem exists_sites (k : 𝓐.Countable) : ∃ T : Set Site, T.Countable ∧ ∀ g ∈ 𝓐, Lies T g := by
  choose S _ count lies using (inferInstance : Nominal E).1
  exact ⟨_, k.biUnion fun g _ => count g, fun g m => ⟨S g, Set.subset_biUnion_of_mem m, count g, lies g⟩⟩

variable (K) in
structure Movable : Prop where
  eq (s : X.self.Fn) : M.u s = act (u s)
  countable : 𝓐.Countable
  stable {k : K} (a : Deg H) : (∀ f ∈ 𝓐, Commute (𝐜 k) f) → Sends (M.row a) (M.row a) (act (𝐜 k))
  undo {B : Set X.self.Fn} : B.Finite → (∀ s ∈ B, ∃ D, s ∈ Diagonal.secs X D) → ∃ θ : Kˣ, ∀ f ∈ 𝓐 ∪ u '' B, SemiconjBy (𝐜 θ) (moveHom J f) f

namespace Movable
variable {M act c u J 𝓐} (h : M.Movable K act c u J 𝓐) {θ τ : Kˣ} (first : ∀ f ∈ 𝓐, SemiconjBy (c (emb K Ψ θ)) (moveHom J f) f) {e : K}
  (off : Lies (Set.range J)ᶜ e) (n : ℕ)

theorem commute {T} {k : K} {f : E} (a : Lies (J '' T)ᶜ k) (b : Lies T f) : Commute (𝐜 k) (moveHom J f) :=
  ((lies_move J b).apart (show Lies (J '' T)ᶜ (𝐜 k) from (lies_emb a : Lies _ (emb K Ψ k)).imp fun _ l =>
    ⟨l.1, l.2.1, fun g m => by rw [← map_smul, l.2.2 g m]⟩) disjoint_compl_right).commute.symm

include off in
theorem commute_all (f : E) : Commute (𝐜 e) (moveHom J f) := commute (by simpa) (Nominal.lies f)

theorem swap {f g k : E} (s : SemiconjBy f g k) (v) : act f (act g v) = act k (act f v) := congr($(s.map act) v)

theorem length_back (g : Module.End 𝒱.R A) (U Z : Submodule 𝒱.R A) : length 𝒱 (U.comap g) (Z.comap g) ≤ length 𝒱 U Z :=
  ((length 𝒱).map_left ..).ge.trans ((length 𝒱).mono_left (U.map_comap_le g))

include h first

theorem change (second : ∀ f ∈ 𝓐, SemiconjBy (𝐜 τ) (moveHom J f) f) {k : K} (comm : ∀ f ∈ 𝓐, Commute (𝐜 k) (moveHom J f)) (a v) :
    (act (𝐜 θ) v ∈ (M.row a).hi → act (𝐜 τ) (act (𝐜 k) v) ∈ (M.row a).hi) ∧ (act (𝐜 θ) v ∈ (M.row a).lo → act (𝐜 τ) (act (𝐜 k) v) ∈ (M.row a).lo) := by
  have s := h.stable (k := τ * k * θ⁻¹) a fun f m => by
    simp only [map_mul]; exact ((second f m).mul_left (comm f m)).mul_left
      (SemiconjBy.units_inv_symm_left (a := .map (c.toRingHom.comp (emb K Ψ).toRingHom).toMonoidHom θ) (first f m))
  rw [show act (𝐜 τ) (act (𝐜 k) v) = act (𝐜 (τ * k * θ⁻¹)) (act (𝐜 θ) v) by simp only [← Module.End.mul_apply, ← map_mul, Units.inv_mul_cancel_right]]
  exact ⟨(s.hi ·), (s.lo ·)⟩

theorem keeps (m : s ∈ sectionsOfDegree X H (b - a)) (v) : (act (𝐜 θ) v ∈ (M.row a).hi → act (𝐜 θ) (act (moveHom J (u s)) v) ∈ (M.row b).hi) ∧
    (act (𝐜 θ) v ∈ (M.row a).lo → act (𝐜 θ) (act (moveHom J (u s)) v) ∈ (M.row b).lo) := by
  obtain ⟨τ, undo⟩ := h.undo (Set.finite_singleton s) fun _ e => e ▸ ⟨_, m⟩
  have p := h.change first (undo · <| .inl ·) (k := 1) (by simp) a v
  have q := h.change (undo · <| .inl ·) first (k := 1) (by simp) b (act (moveHom J (u s)) v)
  simp only [map_one, Module.End.one_apply, swap (undo _ (.inr ⟨s, rfl, rfl⟩)), ← h.eq] at p q
  exact ⟨(q.1 <| (M.sends m).hi <| p.1 ·), (q.2 <| (M.sends m).lo <| p.2 ·)⟩

def corner : Sheet (Fin n → A) X H 𝒱 where
  u s := (act (moveHom J (u s))).compLeft _
  action := ⟨by simp only [map_one]; rfl, fun _ _ => by simp only [map_add]; rfl, fun _ _ => by simp only [map_mul]; rfl⟩
  row a := piPair fun _ => ⟨((M.row a).hi.comap (act (𝐜 θ))).map (act (𝐜 e)), (M.row a).lo.comap (act (𝐜 θ)), ne_top_of_le_ne_top (M.row a).finite <|
    ((length 𝒱).map_left ..).trans_le (((length 𝒱).anti_right fun v => (h.change first first (fun f _ => commute_all off f) a v).2).trans (length_back (act (𝐜 θ)) _ _))⟩
  sends m := ⟨fun v k i _ => let ⟨w, l, e⟩ := k i trivial; ⟨_, (h.keeps first m w).1 l, (swap (commute_all off _) w).trans (congrArg _ e)⟩,
    fun v k i _ => (h.keeps first m _).2 (k i trivial)⟩

set_option maxHeartbeats 800000 in
theorem rank_corner (f : x ⟶ y) : (h.corner first off n).rank f = n * ‖e‖ * M.rank f := by
  classical
  have fin := Set.finite_range fun p : x.ι × y.ι => (f p.1 p.2).1
  obtain ⟨τ, undo⟩ := h.undo fin (Set.forall_mem_range.2 fun p => ⟨_, (f p.1 p.2).2⟩)
  have second g (m : g ∈ 𝓐) := undo g (.inl m)
  have same a : (M.row a).hi.comap (act (𝐜 θ)) = (M.row a).hi.comap (act (𝐜 τ)) ∧ (M.row a).lo.comap (act (𝐜 θ)) = (M.row a).lo.comap (act (𝐜 τ)) := by
    have p := h.change first second (k := 1) (by simp) a; have q := h.change second first (k := 1) (by simp) a
    simp only [map_one] at p q
    exact ⟨le_antisymm (p · |>.1) (q · |>.1), le_antisymm (p · |>.2) (q · |>.2)⟩
  let M' : Sheet A X H 𝒱 := ⟨fun s => act (moveHom J (u s)), .of (act.comp ((moveHom J).comp u)), fun _ => ⟨⊥, ⊥, ((length 𝒱).eq_zero le_rfl).trans_ne (by simp)⟩, fun _ => ⟨bot_le, bot_le⟩⟩
  let U := (Submodule.pi .univ fun i => (M.row (x.X i).deg).hi.comap (act (𝐜 θ))).map (M'.lin f)
  let Z := Submodule.pi .univ fun j => (M.row (y.X j).deg).lo.comap (act (𝐜 θ))
  let φ : Ψ →+* Module.End 𝒱.R (y.ι → A) := .mk' ⟨⟨fun k => (act (c k)).compLeft _, by simp only [map_one]; rfl⟩, fun _ _ => by simp only [map_mul]; rfl⟩
    fun _ _ => by simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_add]; rfl
  have onto := (Module.End.isUnit_iff _).1 (((τ.isUnit.map (emb K Ψ)).map c).map act)
  have back : U.map (φ (emb K Ψ τ)) = (M.rows x).hi.map (M.lin f) := by
    change (Submodule.map _ _).map ((act (𝐜 τ)).compLeft _) = _
    rw [← Submodule.map_comp, lin_comm (M' := M) _ fun i j v => (swap (undo _ (.inr ⟨_, ⟨(i, j), rfl⟩, rfl⟩)) v).trans congr($(h.eq _) _).symm, Submodule.map_comp, map_pi]
    simp only [same, Submodule.map_comap_eq_of_surjective onto.2]; rfl
  have size : length 𝒱 U Z = length 𝒱 ((M.rows x).hi.map (M.lin f)) (M.rows y).lo := by
    rw [← back, Gauge.map_left _ (φ _)]; simp only [Z, fun a => (same a).2]; rfl
  obtain ⟨T, count, lies⟩ := exists_sites (h.countable.union (fin.image u).countable)
  have rule {k} (l : Lies (J '' T)ᶜ k) := h.change first first fun g m => commute l (lies g (.inl m))
  have cut {k} (l : Lies (J '' T)ᶜ k) : U.map (φ (emb K Ψ k)) = (Submodule.pi .univ fun i => ((M.row (x.X i).deg).hi.comap (act (𝐜 θ))).map (act (𝐜 k))).map (M'.lin f) := by
    rw [← map_pi, ← Submodule.map_comp, ← Submodule.map_comp, ← lin_comm (M := M') _ fun i j => swap (commute l (lies _ (.inr ⟨_, ⟨(i, j), rfl⟩, rfl⟩)))]; rfl
  have hi : IsFull K φ (J '' T) U := fun k l v m => by
    obtain ⟨w, i, eq⟩ := (cut l).le ⟨v, m, rfl⟩
    exact ⟨w, fun j _ => let ⟨z, m, eq⟩ := i j trivial; eq ▸ (rule l _ z).1 m, eq⟩
  have lo : IsFull K φ (J '' T) Z := fun k l v m j _ => (rule l _ _).2 (m j trivial)
  have away : Lies (J '' T)ᶜ e := off.mono (Set.compl_subset_compl.2 (Set.image_subset_range ..))
  have share := real_cut hi lo (count.image J) (size.trans_ne (ne_top_of_le_ne_top (M.rows y).finite ((length 𝒱).mono_left (Submodule.map_le_iff_le_comap.2 (M.sends_lin f).hi)))) away
  let flip : (y.ι → Fin n → A) →ₗ[𝒱.R] Fin n → y.ι → A := ⟨⟨Function.swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have whole : length 𝒱 (((h.corner first off n).rows x).hi.map ((h.corner first off n).lin f)) ((h.corner first off n).rows y).lo =
      length 𝒱 (.pi .univ fun _ : Fin n => U.map (φ (emb K Ψ e))) (.pi .univ fun _ => Z) := by
    rw [show ((h.corner first off n).rows y).lo = .comap flip (.pi .univ fun _ => Z) from le_antisymm (fun _ m i _ j _ => m j trivial i trivial) fun _ m i _ j _ => m j trivial i trivial,
      ← Gauge.map_left, cut away, ← map_pi, ← Submodule.map_comp]
    have key v : flip ((h.corner first off n).lin f v) = (M'.lin f).compLeft _ (Function.swap v) := funext₂ fun i j =>
      (congrFun (lin_apply ..) i).trans ((Finset.sum_apply ..).trans (M'.lin_apply f (v · i) j).symm)
    congr 1
    exact le_antisymm (fun _ ⟨v, m, e⟩ => ⟨_, fun i _ j _ => m j trivial i trivial, (key v).symm.trans e⟩)
      fun _ ⟨v, m, e⟩ => ⟨Function.swap v, fun i _ j _ => m j trivial i trivial, (key _).trans e⟩
  rw [rank, Gauge.real, whole, Gauge.pi, Finset.sum_const, ENNReal.toReal_nsmul, ← Gauge.real, share, rank, Gauge.real, Gauge.real, size]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end Movable
end FormsAsCovers.Summit.Far.Subquotient₃.Sheet
