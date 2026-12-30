import Gln.GaussianModel.ArthurParameters.Tower.TotalModule
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Vanishing
import Gln.GaussianModel.Ramanujan.Variety.Koszul.RightResolution

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Variety Spectator Function Axes Pairing Descent

noncomputable section

set_option linter.unusedSectionVars false

variable {k : Type} [Field k] {q : ℕ} {X : Variety k} {R : Type} [Ring R] [BigLength R] {𝔏 𝔅 : (base k q).Alg} {𝒜 : X.Alg} {N N' : Spectator.Sheaf 𝔏}

theorem exists_regular (c : ℕ) : ∃ n : ℕ, ∀ {M F : (base k q).Mod} (u : M ⟶ F) (v : Fin (q + 1) → (F ⟶ M.twist (c : ℤ))), (∀ l m, v l (u m) = var k l ^ c • m) →
    (∀ j i : ℕ, (F.H (i + 1)).deg (j : ℤ) = ⊥) → ∀ j ≥ n, ∀ i, (M.H (i + 1)).deg (j : ℤ) = ⊥ := by
  obtain ⟨d, zero⟩ := (base k q).exists_H_eq_zero
  suffices ∀ (n : ℕ) {M F : (base k q).Mod} (u : M ⟶ F) (v : Fin (q + 1) → (F ⟶ M.twist (c : ℤ))), (∀ l m, v l (u m) = var k l ^ c • m) →
      (∀ j i : ℕ, (F.H (i + 1)).deg (j : ℤ) = ⊥) → ∀ j ≥ n * c, ∀ i, d ≤ i + n → (M.H (i + 1)).deg (j : ℤ) = ⊥ from
    ⟨d * c, fun u v e h j l i => this d u v e h j l i (by simp)⟩
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ i l => eq_bot_iff.2 fun x _ => zero _ _ (by omega) x
  | succ n ih =>
  intro M F u v e good j le i l
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show c ≤ j by nlinarith)
  obtain ⟨w, hw⟩ : ∃ w : (Mod.pi fun _ : Fin (q + 1) => F) ⟶ M.twist (c : ℤ), ∀ l m, w (Pi.single l (u m)) = var k l ^ c • m :=
    ⟨⟨∑ l, (v l).hom ∘ₗ LinearMap.proj l, fun h => by rw [LinearMap.sum_apply]; exact sum_mem fun l _ => (v l).map_mem (h l trivial)⟩,
      fun l m => by simp [Pi.single_apply, apply_ite, e]⟩
  have good' (j i : ℕ) := (Mod.H_pi_eq_bot (L := fun _ : Fin (q + 1) => F)).2 fun _ => good j i
  have E : (base k q).ShortExact (Mod.incl _ w.hom.ker).hom w.hom :=
    .ker ((Submodule.mkQ_surjective _).forall.2 fun m => torsion_of_var fun l => (Submodule.Quotient.mk_eq_zero _).2 ⟨_, hw l m⟩)
  refine (M.cohomologyDegreePart_twist (c : ℤ) _ (j : ℤ)).symm.trans (E.bot₃ (good' j i) (ih (Mod.incl _ w.hom.ker) (fun l =>
    ⟨(LinearMap.lsmul _ _ (var k l ^ c) - LinearMap.single _ (fun _ => F) l ∘ₗ u.hom ∘ₗ w.hom).codRestrict _ fun x => by simp [hw],
      fun {g x} h => sub_mem ((Mod.pi fun _ => F).smul_mem' (var_mem l c rfl) h (add_comm ..)) fun a _ => ?_⟩) (fun l m => Subtype.ext ?_) good' j (by nlinarith) _ (by omega)))
  · change Pi.single (M := fun _ => F) l (u (w x)) a ∈ _
    rw [Pi.single_apply]; split_ifs; exacts [u.map_mem (w.map_mem h), zero_mem _]
  · change var k l ^ c • m.1 - Pi.single (M := fun _ => F) l (u (w m.1)) = var k l ^ c • m.1
    rw [show w m.1 = 0 from m.2]; simp

structure IsSections (α : N.Second 𝔅) (W : Bundle 𝔅) (n : ℕ) (N' : Spectator.Sheaf 𝔏) where
  val : N'.mod →ₗ[𝔏.B] W.ι → N.mod
  injective : Injective val
  range {x} : (∃ m, val m = x) ↔ ∀ i a, ∑ b, α.ρ (W.e i a b) (x b) = var k i ^ W.c • x a
  mem {j : ℤ} {m} : m ∈ N'.mod.deg j ↔ ∀ a, val m a ∈ N.mod.deg (j + n + W.twist : ℤ)

theorem sum_ρ (α : N.Second 𝔅) (W : Bundle 𝔅) (i l a b m) : ∑ d, α.ρ (W.e i a d) (α.ρ (W.e l d b) m) = var k i ^ W.c • α.ρ (W.e l a b) m := by
  have := congr(α.ρ ($(W.mul i l) a b) m)
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, Spectator.coord, ← map_pow, Module.End.mul_apply, α.ρ_algebraMap] at this
  exact .trans (by simp [Matrix.mul_apply]) this

variable (k q) in
theorem exists_sections (c : ℕ) : ∃ n₀ : ℕ, ∀ {𝔏 𝔅 : (base k q).Alg} {N : Spectator.Sheaf 𝔏} (α : N.Second 𝔅) (W : Bundle 𝔅), W.c ≤ c → ∀ n ≥ n₀,
    ∃ N', Nonempty (IsSections α W n N') := by
  choose n₀ reg using exists_regular (k := k) (q := q)
  refine ⟨(Finset.Iic c).sup n₀, fun {𝔏 𝔅 N} α W le n hn => ?_⟩
  let F := Sheaf.pi fun _ : W.ι => N.twist W.twist
  obtain ⟨E, hE⟩ : ∃ E : Fin (q + 1) → (F ⟶ F.twist W.c), ∀ l x a, (E l).hom x a = ∑ b, α.ρ (W.e l a b) (x b) :=
    ⟨fun l => ⟨.pi fun a => ∑ b, α.ρ (W.e l a b) ∘ₗ LinearMap.proj b, fun {j x} h a _ => by
      rw [SetLike.mem_coe, LinearMap.pi_apply, LinearMap.sum_apply]
      exact sum_mem fun b _ => Mod.mem_of_eq N.mod (α.mem (W.mem l a b) (h b trivial)) (show (W.c + (j + W.twist) : ℤ) = j + 0 + W.c + W.twist by omega)⟩,
      fun _ _ _ => LinearMap.sum_apply ..⟩
  let d : F ⟶ Sheaf.pi fun _ : Fin (q + 1) => F.twist W.c := Sheaf.lift fun l => E l - ⟨F.self.ρ (var k l ^ W.c), fun {j _} m =>
    F.mod.smul_mem' (var_mem l W.c rfl) m (show (W.c + j : ℤ) = j + 0 + W.c by omega)⟩
  have ker x : d.hom x = 0 ↔ ∀ i a, ∑ b, α.ρ (W.e i a b) (x b) = var k i ^ W.c • x a :=
    funext_iff.trans (forall_congr' fun l => (sub_eq_zero (a := (E l).hom x)).trans (funext_iff.trans (forall_congr' fun a => (hE l x a).congr_left)))
  clear_value d
  have higher := reg W.c (Mod.incl _ (Sheaf.under d).hom.ker) (fun l => ⟨(Sheaf.under (E l)).hom.codRestrict _ fun x => (ker ((E l).hom x)).2 fun i a => by
    simp only [hE, map_sum, Finset.smul_sum, ← sum_ρ]; exact Finset.sum_comm, (Sheaf.under (E l)).map_mem⟩)
    (fun l m => Subtype.ext (funext fun a => (hE l m.1 a).trans ((ker _).1 m.2 l a))) fun j => (F.good j).higher
  refine ⟨@Spectator.Sheaf.mk _ _ _ _ ((Mod.ker (Sheaf.under d)).twist (n : ℤ)) (inferInstanceAs (Module 𝔏.B d.hom.ker))
    (inferInstanceAs (IsScalarTower (base k q).A 𝔏.B d.hom.ker)) (fun h m => Mod.mem_of_eq F.mod (F.smul_mem h m) (add_assoc ..).symm)
    (fun j => have := F.finite (j + n); FiniteDimensional.of_injective ((Mod.incl _ (Sheaf.under d).hom.ker).part (j + n : ℤ)) fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :)))
    fun j => Mod.good_twist.2 (.of (fun m h t => (F.good (j + n)).toCohomology_injective_submodule _ m h (toH_eq_zero.2 t))
      (fun _ => (F.good (j + n)).toCohomology_surjective_ker (Sheaf.good _ (j + n)) (Sheaf.under d)) (higher (j + n) (le_add_left ((Finset.le_sup (Finset.mem_Iic.2 le)).trans hn)))),
    ⟨d.hom.ker.subtype, Subtype.val_injective, .trans ⟨fun h => h.elim fun m e => e ▸ m.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩ (ker _), ⟨fun h a => h a trivial, fun h a _ => h a⟩⟩⟩

section

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {M N : GrMod 𝒜 (ModuleCat.{0} R)}

theorem isIso_of_ray (f : M ⟶ N) (h : ∀ i (n : ℕ), ∃ l : ℕ, (∀ m, f.app (n • 𝔸.h) m = 0 → 𝔸.x i ^ l • Tot.of M _ m = 0) ∧
    ∀ y, ∃ x, Tot.map f x = 𝔸.x i ^ l • Tot.of N (n • 𝔸.h) y) : IsIso ((𝔸.of R).map f) := by
  have key {M : GrMod 𝒜 (ModuleCat.{0} R)} (h : ∀ i (n : ℕ) m, ∃ l : ℕ, 𝔸.x i ^ l • Tot.of M (n • 𝔸.h) m = 0) : 𝔸.negligible R M := fun i => by
    simpa using (faint_iff (𝔸 := 𝔸) (x := 1) (M := M) i).2 fun n => .of_ker (0 : _ →ₗ[R] PUnit) (by simp) fun m _ => (h i n m).imp (by simp)
  refine (isIso_of_iff f).2 ⟨key fun i n m => (h i n).imp fun l h => Tot.map_injective (kernel.ι f) ?_, key fun i n m => (h i n).imp fun l h => ?_⟩
  · rw [Tot.map_smul, Tot.map_of, map_zero]; exact h.1 _ congr(($(kernel.condition f)).app _ m)
  obtain ⟨m, rfl⟩ := (ModuleCat.epi_iff_surjective ((cokernel.π f).app _)).1 inferInstance m
  obtain ⟨x, e⟩ := h.2 m
  rw [← Tot.map_of, ← Tot.map_smul, ← e, ← LinearMap.comp_apply, ← Tot.map_comp, cokernel.condition, Tot.map_zero']; rfl

end

theorem Segre.nsmul_deg (c : Segre q X) (n : ℕ) : n • c.coords.S.deg = (n • c.S.deg, (n : ℤ)) := Prod.ext rfl (nsmul_one (A := ℤ) n)

theorem Segre.extra (c : Segre q X) {f : (c.big 𝒜 𝔅).Large R → ℝ} (add : ∀ {A B C}, IsExt A B C → isFin _ A → isFin _ C → f B = f A + f C) {E} (fin : isFin _ E) (n : ℕ) :
    extra q (fun s => f (((c.big 𝒜 𝔅).twist R ((c.acts 𝒜 𝔅).τ ((s + 1) * n : ℕ))).obj E)) = f E := by
  refine .trans ?_ (extra_twist (g := (c.acts 𝒜 𝔅).τ n) (fun l => central _ (elementT X l ^ n)) (fun l => Alg.algebraMap_mem _ (baseCoordinate_pow_mem_deg l n)) (fun i => ⟨n, ?_⟩) add fin)
  · simp only [← map_nsmul, nsmul_eq_mul, Nat.cast_mul]
  · rw [← map_pow, mul_pow, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)

namespace Values

variable (V : Values 𝔏 𝒜 (ModuleCat.{0} R)) (α : N.Second 𝔅) (c : Segre q X) {W : Bundle 𝔅} {n : ℕ}

def tot (g : X.G) (j : ℕ) : (V.Φ.obj (N.twist j)).obj g →ₗ[R] Tot (V.total α) := Tot.of (V.total α) (g, (j : ℤ))

theorem inl_smul {g g' x} (h : x ∈ 𝒜.deg (g' - g)) (j m) : inl 𝒜 𝔅 x • V.tot α g j m = V.tot α g' j ((V.Φ.obj (N.twist j)).act g g' x m) :=
  (Tot.smul_of (V.total α) (a := (g, (j : ℤ))) (b := (g', (j : ℤ))) (inl_mem h) (Prod.ext (sub_add_cancel ..) (zero_add _)) m).trans
    congr(V.tot α g' j ($((V.balanced α).act_inl g g' (j : ℤ) x) m))

theorem inr_smul (a b : ℕ) {y} (h : y ∈ 𝔅.deg (b - a : ℤ)) (g m) : inr 𝒜 𝔅 y • V.tot α g a m = V.tot α g b ((V.Φ.map (α.hom a b h)).app g m) :=
  (Tot.smul_of (V.total α) (a := (g, (a : ℤ))) (b := (g, (b : ℤ))) (inr_mem h) (Prod.ext (zero_add _) (sub_add_cancel (b : ℤ) a)) m).trans
    congr(V.tot α g b ($(V.act_inr α g a b h) m))

theorem app_app {A B C} (u : A ⟶ B) (v : B ⟶ C) (g m) : (V.Φ.map v).app g ((V.Φ.map u).app g m) = (V.Φ.map (u ≫ v)).app g m := by simp

theorem sum_app {A B} {ι : Type} [Fintype ι] (u : ι → (A ⟶ B)) (g m) : ∑ i, (V.Φ.map (u i)).app g m = (V.Φ.map (∑ i, u i)).app g m := by simp

variable {α}

abbrev _root_.ArthurParameters.Tower.IsSections.hom (S : IsSections α W n N') (j : ℕ) (b : W.ι) : N'.twist j ⟶ N.twist (j + (n + W.twist)) :=
  ⟨LinearMap.proj b ∘ₗ S.val, fun {i _} h => Mod.mem_of_eq N.mod (S.mem.1 h b) (show (i + j + n + W.twist : ℤ) = i + 0 + (j + (n + W.twist) : ℕ) by omega)⟩

theorem exists_toTimes (S : IsSections α W n N') {F} (con : Concrete (𝒜₀ := (box 𝒜 (selfAlg (base k q))).deg) (toBox 𝒜 𝔅) F
    (fun M : GrMod _ (ModuleCat.{0} R) => ((c.acts 𝒜 𝔅).sections W M : Set (W.ι → Tot M))) ((c.acts 𝒜 𝔅).τ n + (c.acts 𝒜 𝔅).τ W.twist)) :
    ∃ u : V.total N'.self ⟶ F.obj (V.total α), ∀ g (j : ℕ) m b, con.val _ (g, (j : ℤ)) (u.app (g, (j : ℤ)) m) b = V.tot α g _ ((V.Φ.map (S.hom j b)).app g m) := by
  have ex g (j : ℕ) : ∃ u : (V.Φ.obj (N'.twist j)).obj g →ₗ[R] (F.obj (V.total α)).obj (g, (j : ℤ)),
      ∀ m b, con.val _ _ (u m) b = V.tot α g _ ((V.Φ.map (S.hom j b)).app g m) := by
    refine (exists_lift (con.injective (V.total α) (g, (j : ℤ))) (LinearMap.pi fun b => V.tot α g _ ∘ₗ ((V.Φ.map (S.hom j b)).app g).hom)
      fun m => con.range.2 ⟨?_, fun l => funext fun a => ?_⟩).imp fun _ e m => congrFun (e m)
    · convert (show HasDeg (M := V.total α) (g, ((j + (n + W.twist) : ℕ) : ℤ)) fun b => V.tot α g _ ((V.Φ.map (S.hom j b)).app g m) from fun _ => ⟨_, rfl⟩) using 1
      exacts [Prod.ext (show g + (0 + 0) = g by simp) rfl, rfl]
    have e : ((W.c : ℕ) : ℤ) = (j + (n + W.twist) + W.c : ℕ) - (j + (n + W.twist) : ℕ) := by omega
    refine (Finset.sum_congr rfl fun b _ => V.inr_smul α _ _ (e ▸ W.mem l a b) g _).trans (.trans ?_ (V.inr_smul α _ _ (e ▸ coord_pow_mem 𝔅 l W.c) g _).symm)
    simp only [← map_sum, app_app, sum_app]
    congr 5
    refine Spectator.Sheaf.hom_ext fun x => ?_
    rw [Sheaf.sum_hom, LinearMap.sum_apply]
    exact (S.range.1 ⟨x, rfl⟩ l a).trans ((α.ρ_algebraMap ..).symm.trans (congrArg (α.ρ · _) (map_pow ..)))
  choose u hu using ex
  refine ⟨GrMod.homMk (fun a : X.G × ℤ => match a with | (g, (j : ℕ)) => ModuleCat.ofHom (u g j) | (_, .negSucc _) => 0) ?_, hu⟩
  rintro ⟨g, a | a⟩ ⟨g', b⟩ z hz
  swap; · exact (GrMod.isZero_iff.1 (V.Φ.map_isZero (Sheaf.isZero_twists (Int.negSucc_lt_zero a))) g).eq_of_src ..
  refine box_induction hz (fun x hx y hy => ?_) fun _ _ a b => by rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, a, b]
  obtain b | b := b
  swap
  · obtain rfl : y = 0 := (N'.self.nonneg (Int.negSucc b - a) (by omega)).le hy
    rw [map_zero, mul_zero, map_zero, map_zero, zero_comp, comp_zero]
  refine ModuleCat.hom_ext (LinearMap.ext fun m => con.injective _ _ (.trans (funext fun d => ?_) (con.act (u g a m) (box_mem hx hy)).symm))
  have hy' : algebraMap (base k q).A 𝔅.B y ∈ 𝔅.deg ((b + (n + W.twist) : ℕ) - (a + (n + W.twist) : ℕ) : ℤ) :=
    Mod.mem_of_eq 𝔅.mod (𝔅.algebraMap_mem hy) (show (b - a : ℤ) = _ by omega)
  refine (hu g' b _ d).trans ?_
  rw [Pi.smul_apply, (toBox 𝒜 𝔅).map_mul, toBox_inl, toBox_inr, mul_smul]
  refine .trans ?_ ((congrArg (fun t => inl 𝒜 𝔅 x • inr 𝒜 𝔅 _ • t) (hu g a m d)).trans ((congrArg _ (V.inr_smul α _ _ hy' g _)).trans (V.inl_smul α hx _ _))).symm
  refine congrArg _ (ConcreteCategory.congr_hom (?_ : (V.total N'.self).act (g, (a : ℤ)) (g', (b : ℤ)) _ ≫ (V.Φ.map (S.hom b d)).app g' =
    ((V.Φ.map (S.hom a d)).app g ≫ (V.Φ.map (α.hom _ _ hy')).app g) ≫ (V.Φ.obj _).act g g' x) m)
  have comm : S.hom a d ≫ α.hom _ _ hy' = N'.self.family.act (a : ℤ) (b : ℤ) y ≫ S.hom b d := .trans (Spectator.Sheaf.hom_ext (g := N'.self.hom a b hy ≫ S.hom b d) fun t =>
    (α.ρ_algebraMap y _).trans (congrFun (S.val.map_smul_of_tower (show (base k q).A from y) t) d).symm) ((N'.self.family_act a b hy).symm =≫ _)
  rw [← GrMod.comp_app, ← V.Φ.map_comp, comm, V.Φ.map_comp, GrMod.comp_app, Category.assoc, ← GrMod.Hom.comm]
  exact ((V.balanced N'.self).act_mul (g, (a : ℤ)) (g', (b : ℤ)) x y =≫ _).trans (Category.assoc ..)

theorem times_total (S : IsSections α W n N') : Nonempty (((c.acts 𝒜 𝔅).times R W).obj
    (((c.big 𝒜 𝔅).twist R ((c.acts 𝒜 𝔅).τ n)).obj ((Axes.of _ R).obj (V.total α))) ≅ (Axes.of _ R).obj (V.total N'.self)) := by
  have con := ((c.acts 𝒜 𝔅).concrete R W).twist' ((c.acts 𝒜 𝔅).τ n) fun M x => forall_congr' fun i => by
    rw [← (Tot.untwist M _).injective.comp_left.eq_iff (a := column _ x), funext_iff, funext_iff]
    simp only [column, comp_apply, Pi.smul_apply, map_sum, Tot.untwist_smul]
  obtain ⟨u, hu⟩ := V.exists_toTimes c S con
  suffices IsIso (((c.big 𝒜 _).of R).map u) from
    ⟨Functor.mapIso _ (((c.big 𝒜 𝔅).twistOf R _).app _) ≪≫ (deriveOf ..).app _ ≪≫ (asIso (((c.big 𝒜 _).of R).map u)).symm⟩
  generalize GrMod.twistF _ _ _ ⋙ (c.acts 𝒜 𝔅).timesF R W = F at con u hu
  refine isIso_of_ray u fun i j => ⟨W.c, ?_⟩
  rw [show j • (c.big 𝒜 (selfAlg _)).h = _ from c.nsmul_deg j]
  generalize j • c.S.deg = g
  obtain ⟨y, l, e⟩ : ∃ y l, (c.big 𝒜 (selfAlg _)).x i ^ W.c = y * inr 𝒜 (selfAlg (base k q)) (var k l ^ W.c) :=
    ⟨algebraMap _ _ ((X.fst (base k q)).ring (c.S.val i) ^ W.c), c.label i, by
      rw [← map_pow, mul_pow, map_mul, elementT, ← map_pow (X.snd (base k q)).ring, algebraMap_snd]; rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : W.ι → (N.twist (j + (n + W.twist)) ⟶ N'.twist (j + W.c)), ∀ b m a, S.val ((r b).hom m) a = α.ρ (W.e l a b) m := by
    choose r hr using fun b => exists_lift S.injective (LinearMap.pi fun a => α.ρ (W.e l a b)) fun m => S.range.2 fun _ _ => sum_ρ ..
    replace hr b m a : S.val (r b m) a = α.ρ (W.e l a b) m := congrFun (hr b m) a
    exact ⟨fun b => ⟨r b, fun {i m} h => (S.mem (j := i + 0 + (j + W.c : ℕ))).2 fun a => hr b m a ▸ Mod.mem_of_eq N.mod (α.mem (W.mem l a b) h)
      (show (W.c + (i + (j + (n + W.twist) : ℕ)) : ℤ) = _ by omega)⟩, hr⟩
  simp only [e, mul_smul]
  refine ⟨fun m z => ?_, fun t => ?_⟩
  · have : N'.self.hom j (j + W.c) (var_mem l W.c) = ∑ b, S.hom j b ≫ r b := Spectator.Sheaf.hom_ext fun x => S.injective (funext fun a => by
      rw [Sheaf.sum_hom, LinearMap.sum_apply, map_sum, Finset.sum_apply]
      exact (congrFun (S.val.map_smul_of_tower (var k l ^ W.c) x) a).trans ((S.range.1 ⟨x, rfl⟩ l a).symm.trans (Finset.sum_congr rfl fun b _ => (hr ..).symm)))
    refine (congrArg _ ((V.inr_smul N'.self j (j + W.c) (var_mem l W.c) g m).trans ?_)).trans (smul_zero y)
    have z b : (V.Φ.map (S.hom j b)).app g m = 0 :=
      (Tot.of_eq_zero (V.total α) (a := (g, ((j + (n + W.twist) : ℕ) : ℤ)))).1 ((hu g j m b).symm.trans (congrFun ((congrArg _ z).trans (map_zero _)) b))
    rw [this, ← sum_app]
    simp only [← app_app, z, map_zero, Finset.sum_const_zero]
  have deg : HasDeg (M := V.total α) (g, ((j + (n + W.twist) : ℕ) : ℤ)) (con.val _ _ t) := by
    convert (con.mem t).1 using 1
    exact Prod.ext (show g = g + (0 + 0) by simp) rfl
  obtain ⟨x, hx⟩ : ∃ x : W.ι → _, ∀ b, V.tot α g (j + (n + W.twist)) (x b) = con.val _ _ t b := Classical.skolem.1 deg
  have mem := inr_mem (𝒜 := 𝒜) (𝔅 := selfAlg (base k q)) (var_mem l W.c rfl)
  refine ⟨y • V.tot N'.self g _ (∑ b, (V.Φ.map (r b)).app g (x b)), (Tot.map_smul ..).trans (congrArg _ ((Tot.map_of ..).trans (.trans (congrArg _ ?_)
    (Tot.smul_of (F.obj (V.total α)) (b := (g, ((j + W.c : ℕ) : ℤ))) mem (Prod.ext (zero_add g) (add_comm (W.c : ℤ) j)) t).symm)))⟩
  refine con.injective _ _ (.trans (funext fun a => (hu g _ _ a).trans ?_) (con.act t (Mod.mem_of_eq (box ..).mod mem
    (Prod.ext (sub_self g).symm (show (W.c : ℤ) = (j + W.c : ℕ) - j by omega)))).symm)
  rw [toBox_inr, map_pow (algebraMap _ _)]
  refine .trans ?_ (congrFun ((con.mem t).2 l) a)
  simp only [map_sum, app_app]
  refine Finset.sum_congr rfl fun b _ => .trans ?_ ((V.inr_smul α _ (j + W.c + (n + W.twist))
    (Mod.mem_of_eq 𝔅.mod (W.mem l a b) (show (W.c : ℤ) = _ by omega)) g (x b)).symm.trans (congrArg _ (hx b)))
  congr 5
  exact Spectator.Sheaf.hom_ext (hr b · a)

end Values

end

end ArthurParameters.Tower
